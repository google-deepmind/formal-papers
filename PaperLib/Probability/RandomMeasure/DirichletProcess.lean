module

public import PaperLib.Probability.RandomMeasure.CompletelyRandom
public import Mathlib.Probability.Distributions.Beta
public import TauCeti.MeasureTheory.Measure.AtomMixture
public import TauCeti.Probability.Distributions.Dirichlet.Basic

import TauCeti.MeasureTheory.Integral.Bind
import TauCeti.Probability.Distributions.Dirichlet.Aggregation
import TauCeti.Probability.Distributions.Dirichlet.Moments
import TauCeti.Probability.Distributions.Dirichlet.StickBreaking.Basic

/-!
# Ferguson's Dirichlet Process, Moment Calculus, and Beta Atom-Mixture Conjugacy

This module develops Ferguson's Dirichlet process on arbitrary measurable spaces: Beta marginals,
normalized intensity and Lebesgue/Bochner Campbell formulas, second-order moment calculus and
non-independence of complementary evaluations, distributional/congruence/pushforward invariance,
the finite-dimensional Gamma--Beta--Dirichlet stick-addition law, Ferguson--Sethuraman Beta
atom-mixture conjugacy, and explicit positive and negative witnesses on `ℝ`.

## Main declarations

- `ProbabilityTheory.IsDirichletProcess`, `ProbabilityTheory.isDirichletProcess_iff`,
  `ProbabilityTheory.isDirichletProcess_iff_fintype`
- `ProbabilityTheory.IsDirichletProcess.hasLaw_partition_fin`,
  `ProbabilityTheory.IsDirichletProcess.hasLaw_partition`,
  `ProbabilityTheory.IsDirichletProcess.hasLaw_real_apply_betaMeasure`
- `ProbabilityTheory.IsDirichletProcess.bind_eq`,
  `ProbabilityTheory.IsDirichletProcess.lintegral_lintegral_eq`,
  `ProbabilityTheory.IsDirichletProcess.integral_integral_eq`
- `ProbabilityTheory.IsDirichletProcess.integral_real_apply`,
  `ProbabilityTheory.IsDirichletProcess.variance_real_apply`,
  `ProbabilityTheory.IsDirichletProcess.covariance_real_apply`,
  `ProbabilityTheory.IsDirichletProcess.integral_mul_real_apply`,
  `ProbabilityTheory.IsDirichletProcess.not_indepFun_apply_compl`,
  `ProbabilityTheory.IsDirichletProcess.not_isCompletelyRandomMeasure`
- `ProbabilityTheory.IsDirichletProcess.of_identDistrib`,
  `ProbabilityTheory.IsDirichletProcess.congr`, `ProbabilityTheory.IsDirichletProcess.map`
- `TauCeti.Probability.dirichletStickAdd`,
  `TauCeti.Probability.map_dirichletStickAdd_prod_betaMeasure_dirichletMeasure`,
  `ProbabilityTheory.IndepFun.hasLaw_dirichletStickAdd`,
  `ProbabilityTheory.IsDirichletProcess.atomMixture_projIcc`
- `ProbabilityTheory.isDirichletProcess_twoAtomDirichletMap`,
  `ProbabilityTheory.not_isDirichletProcess_const_restrict_Icc_volume`

## References

* Emanuele Dolera, Stefano Favaro, *The variance of the Pitman--Yor process:
  Cifarelli--Regazzini-type identities and inversion formulas*, arXiv:2608.10215 (2026) (source
  licensed under CC BY 4.0).
-/

@[expose] public section

noncomputable section

open Filter Function MeasureTheory ProbabilityTheory Set TauCeti TauCeti.Probability
open scoped ENNReal NNReal ProbabilityTheory unitInterval

/-! ### Partition definition and basic projections -/

namespace ProbabilityTheory

section Definition

variable {Ω X : Type*} [MeasurableSpace Ω] [MeasurableSpace X]

/-- A map `D : Ω → Measure X` is a Dirichlet process with base measure `α` under `P` if `P` is a
probability measure, `D` is Giry-measurable, `α` is a finite nonzero measure on `X`, almost every
realization `D ω` is a probability measure, every `α`-null measurable set is almost surely
`D ω`-null, and on every finite measurable partition `A : Fin k → Set X` (`k ≥ 1`) with strictly
positive real `α`-masses the evaluation vector `i ↦ (D ω).real (A i)` in `EuclideanSpace ℝ (Fin k)`
has law `TauCeti.Probability.dirichletMeasure (i ↦ α.real (A i))`. -/
def IsDirichletProcess (P : Measure Ω) (D : Ω → Measure X) (α : Measure X) : Prop :=
  IsProbabilityMeasure P ∧ Measurable D ∧ (α univ ≠ 0 ∧ α univ < ∞) ∧
    (∀ᵐ ω ∂P, IsProbabilityMeasure (D ω)) ∧
    (∀ B : Set X, MeasurableSet B → α B = 0 → ∀ᵐ ω ∂P, D ω B = 0) ∧
    ∀ (k : ℕ) [NeZero k] (A : Fin k → Set X),
      (∀ i, MeasurableSet (A i)) → Pairwise (Disjoint on A) → (⋃ i, A i) = univ →
      (∀ i, 0 < α.real (A i)) →
      HasLaw (fun ω ↦ (EuclideanSpace.equiv (Fin k) ℝ).symm fun i ↦ (D ω).real (A i))
        (dirichletMeasure fun i ↦ α.real (A i)) P

/-- Defining equation for `IsDirichletProcess`. -/
theorem isDirichletProcess_def (P : Measure Ω) (D : Ω → Measure X) (α : Measure X) :
    IsDirichletProcess P D α = (IsProbabilityMeasure P ∧ Measurable D ∧ (α univ ≠ 0 ∧ α univ < ∞) ∧
      (∀ᵐ ω ∂P, IsProbabilityMeasure (D ω)) ∧
      (∀ B : Set X, MeasurableSet B → α B = 0 → ∀ᵐ ω ∂P, D ω B = 0) ∧
      ∀ (k : ℕ) [NeZero k] (A : Fin k → Set X), (∀ i, MeasurableSet (A i)) →
        Pairwise (Disjoint on A) → (⋃ i, A i) = univ → (∀ i, 0 < α.real (A i)) →
        HasLaw (fun ω ↦ (EuclideanSpace.equiv (Fin k) ℝ).symm fun i ↦ (D ω).real (A i))
          (dirichletMeasure fun i ↦ α.real (A i)) P) := rfl

/-- Logical characterization of `IsDirichletProcess`. -/
@[simp, grind =]
theorem isDirichletProcess_iff {P : Measure Ω} {D : Ω → Measure X} {α : Measure X} :
    IsDirichletProcess P D α ↔ IsProbabilityMeasure P ∧ Measurable D ∧ (α univ ≠ 0 ∧ α univ < ∞) ∧
      (∀ᵐ ω ∂P, IsProbabilityMeasure (D ω)) ∧
      (∀ B : Set X, MeasurableSet B → α B = 0 → ∀ᵐ ω ∂P, D ω B = 0) ∧
      ∀ (k : ℕ) [NeZero k] (A : Fin k → Set X), (∀ i, MeasurableSet (A i)) →
        Pairwise (Disjoint on A) → (⋃ i, A i) = univ → (∀ i, 0 < α.real (A i)) →
        HasLaw (fun ω ↦ (EuclideanSpace.equiv (Fin k) ℝ).symm fun i ↦ (D ω).real (A i))
          (dirichletMeasure fun i ↦ α.real (A i)) P := Iff.rfl

section Projections
variable {P : Measure Ω} {D : Ω → Measure X} {α : Measure X}

/-- The sample-space measure of a Dirichlet process is a probability measure. -/
theorem IsDirichletProcess.isProbabilityMeasure (h : IsDirichletProcess P D α) :
    IsProbabilityMeasure P := h.1

/-- A Dirichlet process is measurable into the Giry measurable space of measures. -/
@[fun_prop]
theorem IsDirichletProcess.measurable (h : IsDirichletProcess P D α) : Measurable D := h.2.1

/-- The base measure of a Dirichlet process has nonzero total mass. -/
theorem IsDirichletProcess.base_univ_ne_zero (h : IsDirichletProcess P D α) : α univ ≠ 0 :=
  h.2.2.1.1

/-- The base measure of a Dirichlet process has finite total mass. -/
theorem IsDirichletProcess.base_univ_lt_top (h : IsDirichletProcess P D α) : α univ < ∞ :=
  h.2.2.1.2

/-- The base measure of a Dirichlet process is a finite measure. -/
theorem IsDirichletProcess.isFiniteMeasure_base (h : IsDirichletProcess P D α) :
    IsFiniteMeasure α := ⟨h.base_univ_lt_top⟩

/-- The base measure of a Dirichlet process is nonzero. -/
theorem IsDirichletProcess.neZero_base (h : IsDirichletProcess P D α) : NeZero α :=
  ⟨fun h0 ↦ h.base_univ_ne_zero (by simp [h0])⟩

/-- The total real concentration `α.real Set.univ` of a Dirichlet process is strictly positive. -/
theorem IsDirichletProcess.real_univ_pos (h : IsDirichletProcess P D α) : 0 < α.real univ :=
  ENNReal.toReal_pos h.base_univ_ne_zero h.base_univ_lt_top.ne

/-- Almost every realization of a Dirichlet process is a probability measure. -/
theorem IsDirichletProcess.ae_isProbabilityMeasure (h : IsDirichletProcess P D α) :
    ∀ᵐ ω ∂P, IsProbabilityMeasure (D ω) := h.2.2.2.1

/-- Every measurable set of zero base measure has zero random mass almost surely. -/
theorem IsDirichletProcess.ae_apply_eq_zero (h : IsDirichletProcess P D α) {B : Set X}
    (hB : MeasurableSet B) (hαB : α B = 0) : ∀ᵐ ω ∂P, D ω B = 0 := h.2.2.2.2.1 B hB hαB

/-- Every measurable set of zero base measure has zero real-valued random mass almost surely. -/
theorem IsDirichletProcess.ae_real_apply_eq_zero (h : IsDirichletProcess P D α) {B : Set X}
    (hB : MeasurableSet B) (hαB : α B = 0) : (fun ω ↦ (D ω).real B) =ᵐ[P] 0 :=
  (h.ae_apply_eq_zero hB hαB).mono fun _ hω ↦ by simp [measureReal_def, hω]

/-- On any `Fin k`-indexed measurable partition (`k ≥ 1`) with positive real base masses, the
evaluation vector of a Dirichlet process has the corresponding Dirichlet distribution. -/
theorem IsDirichletProcess.hasLaw_partition_fin (h : IsDirichletProcess P D α)
    {k : ℕ} [NeZero k] {A : Fin k → Set X} (hA : ∀ i, MeasurableSet (A i))
    (hd : Pairwise (Disjoint on A)) (hu : (⋃ i, A i) = univ) (hpos : ∀ i, 0 < α.real (A i)) :
    HasLaw (fun ω ↦ (EuclideanSpace.equiv (Fin k) ℝ).symm fun i ↦ (D ω).real (A i))
      (dirichletMeasure fun i ↦ α.real (A i)) P := h.2.2.2.2.2 k A hA hd hu hpos

/-- On any nonempty finite-type measurable partition `A : ι → Set X` with positive real base
masses, the evaluation vector of a Dirichlet process has the corresponding Dirichlet
distribution on `EuclideanSpace ℝ ι`. -/
theorem IsDirichletProcess.hasLaw_partition {ι : Type*} [Fintype ι] [Nonempty ι]
    (h : IsDirichletProcess P D α) {A : ι → Set X} (hA : ∀ i, MeasurableSet (A i))
    (hd : Pairwise (Disjoint on A)) (hu : (⋃ i, A i) = univ) (hpos : ∀ i, 0 < α.real (A i)) :
    HasLaw (fun ω ↦ (EuclideanSpace.equiv ι ℝ).symm fun i ↦ (D ω).real (A i))
      (dirichletMeasure fun i ↦ α.real (A i)) P := by
  let e : ι ≃ Fin (Fintype.card ι) := Fintype.equivFin ι
  let _ : NeZero (Fintype.card ι) := ⟨Fintype.card_ne_zero⟩
  have hfin := h.hasLaw_partition_fin (A := fun j ↦ A (e.symm j)) (fun j ↦ hA _)
    (fun _ _ hj ↦ hd (e.symm.injective.ne hj)) ((e.symm.surjective.iUnion_comp A).trans hu)
    (fun j ↦ hpos _)
  have hm : HasLaw (LinearIsometryEquiv.piLpCongrLeft 2 ℝ ℝ e.symm)
      (dirichletMeasure ((fun j ↦ α.real (A (e.symm j))) ∘ e))
      (dirichletMeasure fun j ↦ α.real (A (e.symm j))) :=
    ⟨(LinearIsometryEquiv.piLpCongrLeft 2 ℝ ℝ e.symm).continuous.measurable.aemeasurable,
      map_reindex_dirichletMeasure (e := e.symm)
        (a := fun j ↦ α.real (A (e.symm j)))⟩
  refine (show HasLaw (_ ∘ _) (dirichletMeasure fun i ↦ α.real (A i)) P by
    simpa only [Function.comp_def, Equiv.symm_apply_apply] using hm.comp hfin).congr
      (.of_forall fun ω ↦ ?_)
  ext i; change (D ω).real (A i) = (LinearIsometryEquiv.piLpCongrLeft 2 ℝ ℝ e.symm
    ((EuclideanSpace.equiv (Fin (Fintype.card ι)) ℝ).symm fun j ↦ (D ω).real (A (e.symm j)))) i
  rw [LinearIsometryEquiv.piLpCongrLeft_apply]
  exact congrArg (fun j ↦ (D ω).real (A j)) (e.symm_apply_apply i).symm

end Projections

/-- Characterization of `ProbabilityTheory.IsDirichletProcess` quantifying over all nonempty
`Fintype` partition index types `ι : Type`. -/
theorem isDirichletProcess_iff_fintype {P : Measure Ω} {D : Ω → Measure X} {α : Measure X} :
    IsDirichletProcess P D α ↔ IsProbabilityMeasure P ∧ Measurable D ∧ (α univ ≠ 0 ∧ α univ < ∞) ∧
      (∀ᵐ ω ∂P, IsProbabilityMeasure (D ω)) ∧
      (∀ B : Set X, MeasurableSet B → α B = 0 → ∀ᵐ ω ∂P, D ω B = 0) ∧
      ∀ (ι : Type) [Fintype ι] [Nonempty ι] (A : ι → Set X), (∀ i, MeasurableSet (A i)) →
        Pairwise (Disjoint on A) → (⋃ i, A i) = univ → (∀ i, 0 < α.real (A i)) →
        HasLaw (fun ω ↦ (EuclideanSpace.equiv ι ℝ).symm fun i ↦ (D ω).real (A i))
          (dirichletMeasure fun i ↦ α.real (A i)) P :=
  ⟨fun h ↦ ⟨h.1, h.2.1, h.2.2.1, h.2.2.2.1, h.2.2.2.2.1,
    fun _ _ _ _ hA hd hu hpos ↦ h.hasLaw_partition hA hd hu hpos⟩,
    fun ⟨hP, hD, hα, hprob, hnull, hpart⟩ ↦ ⟨hP, hD, hα, hprob, hnull, fun k _ ↦ hpart (Fin k)⟩⟩

end Definition

/-! ### Beta marginals, boundary rigidity, Campbell formulas, and second-order moments -/

section MarginalsAndMoments
variable {Ω X : Type*} [MeasurableSpace Ω] [MeasurableSpace X]
  {P : Measure Ω} {D : Ω → Measure X} {α : Measure X}

/-- If `α Bᶜ = 0` for measurable `B`, then `D ω B = 1` almost surely. -/
theorem IsDirichletProcess.ae_apply_eq_one_of_compl (h : IsDirichletProcess P D α) {B : Set X}
    (hB : MeasurableSet B) (hαBc : α Bᶜ = 0) : ∀ᵐ ω ∂P, D ω B = 1 := by
  filter_upwards [h.ae_isProbabilityMeasure, h.ae_apply_eq_zero hB.compl hαBc] with ω hωP hω0
  let _ := hωP
  simpa [hω0] using (measure_union disjoint_compl_right hB.compl (μ := D ω)).symm.trans
    (by rw [union_compl_self, measure_univ])

/-- If `α Bᶜ = 0` for measurable `B`, then `(D ω).real B = 1` almost surely. -/
theorem IsDirichletProcess.ae_real_apply_eq_one_of_compl (h : IsDirichletProcess P D α)
    {B : Set X} (hB : MeasurableSet B) (hαBc : α Bᶜ = 0) : (fun ω ↦ (D ω).real B) =ᵐ[P] 1 :=
  (h.ae_apply_eq_one_of_compl hB hαBc).mono fun _ hω ↦ by simp [measureReal_def, hω]

/-- **Beta marginal law of a Dirichlet process.** For any measurable set `B` with `0 < α.real B`
and `0 < α.real Bᶜ`, `ω ↦ (D ω).real B` has law `betaMeasure (α.real B) (α.real Bᶜ)` under `P`. -/
theorem IsDirichletProcess.hasLaw_real_apply_betaMeasure (h : IsDirichletProcess P D α)
    {B : Set X} (hB : MeasurableSet B) (hB_pos : 0 < α.real B) (hBc_pos : 0 < α.real Bᶜ) :
    HasLaw (fun ω ↦ (D ω).real B) (betaMeasure (α.real B) (α.real Bᶜ)) P := by
  let A : Fin 2 → Set X := ![B, Bᶜ]
  have hd : Pairwise (Disjoint on A) := fun i j hij ↦ by
    fin_cases i <;> fin_cases j <;>
      first | exact False.elim (hij rfl) | exact disjoint_compl_right | exact disjoint_compl_left
  have hu : (⋃ i, A i) = univ := by ext x; simp [Fin.exists_fin_two, A, em]
  have hpos : ∀ i, 0 < α.real (A i) := Fin.forall_fin_two.mpr ⟨hB_pos, hBc_pos⟩
  have heval : HasLaw (fun x : EuclideanSpace ℝ (Fin 2) ↦ x 0)
      (betaMeasure (α.real B) (α.real Bᶜ)) (dirichletMeasure fun i ↦ α.real (A i)) :=
    ⟨(EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).continuous.measurable.aemeasurable,
      map_eval_zero_dirichletMeasure_fin_two hpos⟩
  exact (heval.comp (h.hasLaw_partition_fin (Fin.forall_fin_two.mpr ⟨hB, hB.compl⟩)
    hd hu hpos)).congr (.of_forall fun _ ↦ rfl)

/-- **Beta marginal law (concentration-bound form).** Whenever `0 < α.real B < α.real Set.univ`,
`ω ↦ (D ω).real B` has law `betaMeasure (α.real B) (α.real Bᶜ)`. -/
theorem IsDirichletProcess.hasLaw_real_apply_betaMeasure_of_lt (h : IsDirichletProcess P D α)
    {B : Set X} (hB : MeasurableSet B) (hB_pos : 0 < α.real B) (hB_lt : α.real B < α.real univ) :
    HasLaw (fun ω ↦ (D ω).real B) (betaMeasure (α.real B) (α.real Bᶜ)) P := by
  let _ : IsFiniteMeasure α := h.isFiniteMeasure_base
  exact h.hasLaw_real_apply_betaMeasure hB hB_pos (by rw [measureReal_compl hB]; linarith)

/-- For every set `A`, the real mass `ω ↦ (D ω).real A` lies in `[0, 1]` almost surely. -/
theorem IsDirichletProcess.ae_real_apply_mem_Icc (h : IsDirichletProcess P D α) (A : Set X) :
    ∀ᵐ ω ∂P, (D ω).real A ∈ Icc (0 : ℝ) 1 :=
  h.ae_isProbabilityMeasure.mono fun _ hωP ↦ by
    let _ := hωP; exact ⟨measureReal_nonneg, measureReal_le_one⟩

/-- For every measurable set `A`, the real evaluation `ω ↦ (D ω).real A` is measurable. -/
@[fun_prop]
theorem IsDirichletProcess.measurable_real_apply (h : IsDirichletProcess P D α) {A : Set X}
    (hA : MeasurableSet A) : Measurable fun ω ↦ (D ω).real A :=
  ENNReal.measurable_toReal.comp ((Measure.measurable_coe hA).comp h.measurable)

/-- For every measurable set `A` and every `p : ℝ≥0∞`, `ω ↦ (D ω).real A` belongs to `L^p(P)`. -/
theorem IsDirichletProcess.memLp_real_apply (h : IsDirichletProcess P D α) {A : Set X}
    (hA : MeasurableSet A) (p : ℝ≥0∞) : MemLp (fun ω ↦ (D ω).real A) p P := by
  let _ : IsProbabilityMeasure P := h.isProbabilityMeasure
  refine MemLp.of_bound (h.measurable_real_apply hA).aestronglyMeasurable 1 ?_
  filter_upwards [h.ae_real_apply_mem_Icc A] with ω hω
  exact (Real.norm_of_nonneg hω.1).trans_le hω.2

/-- For every measurable set `A`, the real evaluation `ω ↦ (D ω).real A` is `P`-integrable. -/
theorem IsDirichletProcess.integrable_real_apply (h : IsDirichletProcess P D α) {A : Set X}
    (hA : MeasurableSet A) : Integrable (fun ω ↦ (D ω).real A) P :=
  memLp_one_iff_integrable.mp (h.memLp_real_apply hA 1)

/-- **Mean of a Dirichlet process evaluation.** For every measurable set `A`,
`∫ ω, (D ω).real A ∂P = α.real A / α.real Set.univ`. -/
theorem IsDirichletProcess.integral_real_apply (h : IsDirichletProcess P D α) {A : Set X}
    (hA : MeasurableSet A) : ∫ ω, (D ω).real A ∂P = α.real A / α.real univ := by
  let _ : IsProbabilityMeasure P := h.isProbabilityMeasure
  let _ : IsFiniteMeasure α := h.isFiniteMeasure_base
  have hα0 : 0 < α.real univ := h.real_univ_pos
  have hsum : α.real A + α.real Aᶜ = α.real univ := measureReal_add_measureReal_compl hA
  by_cases hA0 : α A = 0
  · rw [integral_congr_ae (h.ae_real_apply_eq_zero hA hA0)]; simp [measureReal_def, hA0]
  · have hA_pos : 0 < α.real A := ENNReal.toReal_pos hA0 (measure_ne_top α A)
    by_cases hAc0 : α Aᶜ = 0
    · have hAcr : α.real Aᶜ = 0 := by simp [measureReal_def, hAc0]
      rw [integral_congr_ae (h.ae_real_apply_eq_one_of_compl hA hAc0),
        show α.real A = α.real univ by linarith, div_self hα0.ne']; simp
    · have hAc_pos : 0 < α.real Aᶜ := ENNReal.toReal_pos hAc0 (measure_ne_top α Aᶜ)
      have hm := (h.hasLaw_real_apply_betaMeasure hA hA_pos hAc_pos).integral_comp
        (f := fun x : ℝ ↦ x) aestronglyMeasurable_id
      simpa only [Function.comp_def, integral_id_betaMeasure hA_pos hAc_pos, hsum] using hm

/-- **Intensity measure of a Dirichlet process.** The Giry mixture `P.bind D` equals the normalized
base probability measure `(α Set.univ)⁻¹ • α`. -/
theorem IsDirichletProcess.bind_eq (h : IsDirichletProcess P D α) : P.bind D = (α univ)⁻¹ • α := by
  let _ : IsProbabilityMeasure P := h.isProbabilityMeasure
  let _ : IsFiniteMeasure α := h.isFiniteMeasure_base
  ext A hA
  rw [Measure.bind_apply hA h.measurable.aemeasurable, smul_apply, smul_eq_mul]
  have hae_ofReal : (fun ω ↦ ENNReal.ofReal ((D ω).real A)) =ᵐ[P] fun ω ↦ D ω A :=
    h.ae_isProbabilityMeasure.mono fun ω hωP ↦ by let _ := hωP; exact ofReal_measureReal
  rw [← lintegral_congr_ae hae_ofReal, ← ofReal_integral_eq_lintegral_ofReal
    (h.integrable_real_apply hA) (ae_of_all _ fun _ ↦ measureReal_nonneg), h.integral_real_apply hA,
    div_eq_inv_mul, ENNReal.ofReal_mul (inv_nonneg.mpr measureReal_nonneg), ofReal_measureReal,
    ENNReal.ofReal_inv_of_pos h.real_univ_pos, ofReal_measureReal]

/-- **Campbell's formula for nonnegative measurable functions under a Dirichlet process.** -/
theorem IsDirichletProcess.lintegral_lintegral_eq (h : IsDirichletProcess P D α)
    {f : X → ℝ≥0∞} (hf : Measurable f) :
    ∫⁻ ω, ∫⁻ x, f x ∂D ω ∂P = (α univ)⁻¹ * ∫⁻ x, f x ∂α := by
  rw [← Measure.lintegral_bind h.measurable.aemeasurable (h.bind_eq ▸ hf.aemeasurable),
    h.bind_eq, lintegral_smul_measure, smul_eq_mul]

private lemma integrable_bind_of_integrable_base (h : IsDirichletProcess P D α)
    {E : Type*} [NormedAddCommGroup E] {f : X → E} (hf : Integrable f α) :
    Integrable f (P.bind D) :=
  h.bind_eq ▸ hf.smul_measure (ENNReal.inv_ne_top.mpr h.base_univ_ne_zero)

/-- Every `α`-integrable Banach-valued function `f` is `D ω`-integrable for `P`-almost every `ω`. -/
theorem IsDirichletProcess.ae_integrable {E : Type*} [NormedAddCommGroup E]
    (h : IsDirichletProcess P D α) {f : X → E} (hf : Integrable f α) :
    ∀ᵐ ω ∂P, Integrable f (D ω) := by
  have hbind := integrable_bind_of_integrable_base h hf
  exact ((Measure.integrable_bind_iff h.measurable.aemeasurable hbind.1).mp hbind).1

/-- For every `α`-integrable Banach-valued function `f`, the random integral `ω ↦ ∫ x, f x ∂D ω` is
`P`-integrable. -/
theorem IsDirichletProcess.integrable_integral {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (h : IsDirichletProcess P D α) {f : X → E} (hf : Integrable f α) :
    Integrable (fun ω ↦ ∫ x, f x ∂D ω) P :=
  Measure.integrable_integral_bind h.measurable.aemeasurable
    (integrable_bind_of_integrable_base h hf)

/-- **Bochner Campbell formula for a Dirichlet process.** For every `α`-integrable Banach-valued
function `f`, `∫ ω, (∫ x, f x ∂D ω) ∂P = (α.real Set.univ)⁻¹ • ∫ x, f x ∂α`. -/
theorem IsDirichletProcess.integral_integral_eq_smul {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] (h : IsDirichletProcess P D α) {f : X → E} (hf : Integrable f α) :
    ∫ ω, (∫ x, f x ∂D ω) ∂P = (α.real univ)⁻¹ • ∫ x, f x ∂α := by
  rw [← Measure.integral_bind h.measurable.aemeasurable (integrable_bind_of_integrable_base h hf),
    h.bind_eq, integral_smul_measure, ENNReal.toReal_inv, measureReal_def]

/-- **Scalar Bochner Campbell formula for a Dirichlet process.** For every `α`-integrable function
`f : X → ℝ`, `∫ ω, (∫ x, f x ∂D ω) ∂P = (α.real Set.univ)⁻¹ * ∫ x, f x ∂α`. -/
theorem IsDirichletProcess.integral_integral_eq (h : IsDirichletProcess P D α)
    {f : X → ℝ} (hf : Integrable f α) :
    ∫ ω, (∫ x, f x ∂D ω) ∂P = (α.real univ)⁻¹ * ∫ x, f x ∂α := by
  simpa only [smul_eq_mul] using h.integral_integral_eq_smul hf

/-- **Variance of a Dirichlet process evaluation.** -/
theorem IsDirichletProcess.variance_real_apply (h : IsDirichletProcess P D α) {A : Set X}
    (hA : MeasurableSet A) :
    Var[fun ω ↦ (D ω).real A; P] =
      α.real A * (α.real univ - α.real A) / (α.real univ ^ 2 * (α.real univ + 1)) := by
  let _ : IsProbabilityMeasure P := h.isProbabilityMeasure
  let _ : IsFiniteMeasure α := h.isFiniteMeasure_base
  have hconst (c : ℝ) : Var[fun _ : Ω ↦ c; P] = 0 := by
    rw [variance_eq_integral aemeasurable_const]; simp
  have hcompl : α.real Aᶜ = α.real univ - α.real A := measureReal_compl hA
  by_cases hA0 : α A = 0
  · have hAr : α.real A = 0 := by simp [measureReal_def, hA0]
    rw [variance_congr (h.ae_real_apply_eq_zero hA hA0), hAr, zero_mul, zero_div]; exact hconst 0
  · have hA_pos : 0 < α.real A := ENNReal.toReal_pos hA0 (measure_ne_top α A)
    by_cases hAc0 : α Aᶜ = 0
    · have hAcr : α.real Aᶜ = 0 := by simp [measureReal_def, hAc0]
      rw [variance_congr (h.ae_real_apply_eq_one_of_compl hA hAc0),
        show α.real univ - α.real A = 0 by linarith [hcompl, hAcr], mul_zero, zero_div]
      exact hconst 1
    · have hAc_pos : 0 < α.real Aᶜ := ENNReal.toReal_pos hAc0 (measure_ne_top α Aᶜ)
      have hbeta := h.hasLaw_real_apply_betaMeasure hA hA_pos hAc_pos
      have hv := variance_map (μ := P) (X := id) (Y := fun ω ↦ (D ω).real A)
        aemeasurable_id hbeta.aemeasurable
      simp only [Function.comp_def, id_eq] at hv
      rw [← hv, hbeta.map_eq, variance_id_betaMeasure hA_pos hAc_pos,
        measureReal_add_measureReal_compl hA, hcompl]

/-- **Disjoint covariance of a Dirichlet process.** -/
theorem IsDirichletProcess.covariance_real_apply_of_disjoint (h : IsDirichletProcess P D α)
    {A B : Set X} (hA : MeasurableSet A) (hB : MeasurableSet B) (hAB : Disjoint A B) :
    cov[fun ω ↦ (D ω).real A, fun ω ↦ (D ω).real B; P] =
      -(α.real A * α.real B) / (α.real univ ^ 2 * (α.real univ + 1)) := by
  let _ : IsProbabilityMeasure P := h.isProbabilityMeasure
  let _ : IsFiniteMeasure α := h.isFiniteMeasure_base
  have hα0 : 0 < α.real univ := h.real_univ_pos
  have hae_union : (fun ω ↦ (D ω).real (A ∪ B)) =ᵐ[P] fun ω ↦ (D ω).real A + (D ω).real B :=
    h.ae_isProbabilityMeasure.mono fun ω hωP ↦ by let _ := hωP; exact measureReal_union hAB hB
  have hvar_union := h.variance_real_apply (hA.union hB)
  rw [variance_congr hae_union, measureReal_union hAB hB,
    variance_fun_add (h.memLp_real_apply hA 2) (h.memLp_real_apply hB 2),
    h.variance_real_apply hA, h.variance_real_apply hB] at hvar_union
  have hden : α.real univ ^ 2 * (α.real univ + 1) ≠ 0 := by positivity
  field_simp [hden] at hvar_union ⊢; linarith

/-- Disjoint measurable regions have nonpositive mass covariance under a Dirichlet process. -/
theorem IsDirichletProcess.covariance_real_apply_nonpos_of_disjoint (h : IsDirichletProcess P D α)
    {A B : Set X} (hA : MeasurableSet A) (hB : MeasurableSet B) (hAB : Disjoint A B) :
    cov[fun ω ↦ (D ω).real A, fun ω ↦ (D ω).real B; P] ≤ 0 := by
  have hα0 : 0 < α.real univ := h.real_univ_pos
  rw [h.covariance_real_apply_of_disjoint hA hB hAB, neg_div]
  exact neg_nonpos.mpr (div_nonneg (mul_nonneg measureReal_nonneg measureReal_nonneg)
    (by positivity))

/-- **General covariance formula for a Dirichlet process.** -/
theorem IsDirichletProcess.covariance_real_apply (h : IsDirichletProcess P D α)
    {A B : Set X} (hA : MeasurableSet A) (hB : MeasurableSet B) :
    cov[fun ω ↦ (D ω).real A, fun ω ↦ (D ω).real B; P] =
      (α.real univ * α.real (A ∩ B) - α.real A * α.real B) /
        (α.real univ ^ 2 * (α.real univ + 1)) := by
  let _ : IsProbabilityMeasure P := h.isProbabilityMeasure
  let _ : IsFiniteMeasure α := h.isFiniteMeasure_base
  have hα0 : 0 < α.real univ := h.real_univ_pos
  have hAs : MeasurableSet (A \ B) := hA.diff hB
  have hBs : MeasurableSet (B \ A) := hB.diff hA
  have hAB : MeasurableSet (A ∩ B) := hA.inter hB
  have haeA : (fun ω ↦ (D ω).real A) =ᵐ[P]
      ((fun ω ↦ (D ω).real (A \ B)) + fun ω ↦ (D ω).real (A ∩ B)) :=
    h.ae_isProbabilityMeasure.mono fun ω hωP ↦ by
      let _ := hωP; exact (measureReal_sdiff_add_inter hB).symm
  have haeB : (fun ω ↦ (D ω).real B) =ᵐ[P]
      ((fun ω ↦ (D ω).real (B \ A)) + fun ω ↦ (D ω).real (A ∩ B)) :=
    h.ae_isProbabilityMeasure.mono fun ω hωP ↦ by
      let _ := hωP; rw [inter_comm]; exact (measureReal_sdiff_add_inter hA).symm
  have hmAs := h.memLp_real_apply hAs 2
  have hmBs := h.memLp_real_apply hBs 2
  have hmAB := h.memLp_real_apply hAB 2
  rw [TauCeti.covariance_congr_ae haeA haeB,
    covariance_add_left hmAs hmAB (hmBs.add hmAB),
    covariance_add_right hmAs hmBs hmAB, covariance_add_right hmAB hmBs hmAB,
    covariance_self hmAB.aemeasurable,
    h.covariance_real_apply_of_disjoint hAs hBs disjoint_sdiff_sdiff,
    h.covariance_real_apply_of_disjoint hAs hAB (disjoint_sdiff_left.mono_right inter_subset_right),
    h.covariance_real_apply_of_disjoint hAB hBs (disjoint_sdiff_right.mono_left inter_subset_left),
    h.variance_real_apply hAB,
    show α.real A = α.real (A \ B) + α.real (A ∩ B) from (measureReal_sdiff_add_inter hB).symm,
    show α.real B = α.real (B \ A) + α.real (A ∩ B) by
      rw [inter_comm]; exact (measureReal_sdiff_add_inter hA).symm]
  have hden : α.real univ ^ 2 * (α.real univ + 1) ≠ 0 := by positivity
  field_simp [hden]; ring

/-- **Mixed second moment of a Dirichlet process.** -/
theorem IsDirichletProcess.integral_mul_real_apply (h : IsDirichletProcess P D α)
    {A B : Set X} (hA : MeasurableSet A) (hB : MeasurableSet B) :
    ∫ ω, (D ω).real A * (D ω).real B ∂P =
      (α.real A * α.real B + α.real (A ∩ B)) / (α.real univ * (α.real univ + 1)) := by
  let _ : IsProbabilityMeasure P := h.isProbabilityMeasure
  have hα0 : 0 < α.real univ := h.real_univ_pos
  have hcov := covariance_eq_sub (h.memLp_real_apply hA 2) (h.memLp_real_apply hB 2)
  simp only [Pi.mul_apply] at hcov
  rw [h.covariance_real_apply hA hB, h.integral_real_apply hA, h.integral_real_apply hB] at hcov
  rw [eq_add_of_sub_eq hcov.symm]
  field_simp [hα0.ne', (by positivity : α.real univ + 1 ≠ 0)]; ring

/-- **Strict negative correlation on nontrivial partitions.** Whenever `0 < α.real A < α.real univ`,
`(D ω).real A` and `(D ω).real Aᶜ` have strictly negative covariance. -/
theorem IsDirichletProcess.covariance_real_apply_compl_neg (h : IsDirichletProcess P D α)
    {A : Set X} (hA : MeasurableSet A) (hA_pos : 0 < α.real A) (hA_lt : α.real A < α.real univ) :
    cov[fun ω ↦ (D ω).real A, fun ω ↦ (D ω).real Aᶜ; P] < 0 := by
  let _ : IsFiniteMeasure α := h.isFiniteMeasure_base
  have hα0 : 0 < α.real univ := h.real_univ_pos
  have hAc_pos : 0 < α.real Aᶜ := by rw [measureReal_compl hA]; linarith
  rw [h.covariance_real_apply_of_disjoint hA hA.compl disjoint_compl_right, neg_div]
  exact neg_lt_zero.mpr (div_pos (mul_pos hA_pos hAc_pos) (by positivity))

/-- Whenever `0 < α.real A < α.real Set.univ`, the real evaluations `(D ω).real A` and
`(D ω).real Aᶜ` are not independent under `P`. -/
theorem IsDirichletProcess.not_indepFun_real_apply_compl (h : IsDirichletProcess P D α)
    {A : Set X} (hA : MeasurableSet A) (hA_pos : 0 < α.real A) (hA_lt : α.real A < α.real univ) :
    ¬ IndepFun (fun ω ↦ (D ω).real A) (fun ω ↦ (D ω).real Aᶜ) P := fun hind ↦
  (h.covariance_real_apply_compl_neg hA hA_pos hA_lt).ne
    (hind.covariance_eq_zero (h.memLp_real_apply hA 2) (h.memLp_real_apply hA.compl 2))

/-- **Non-independence of complementary Dirichlet process evaluations.** Whenever `A` is measurable
with `0 < α.real A < α.real Set.univ`, the `[0, ∞]`-valued evaluations `ω ↦ D ω A` and
`ω ↦ D ω Aᶜ` are not independent under `P` (so `D` is not a completely random measure). -/
theorem IsDirichletProcess.not_indepFun_apply_compl (h : IsDirichletProcess P D α)
    {A : Set X} (hA : MeasurableSet A) (hA_pos : 0 < α.real A) (hA_lt : α.real A < α.real univ) :
    ¬ IndepFun (fun ω ↦ D ω A) (fun ω ↦ D ω Aᶜ) P := fun hind ↦
  h.not_indepFun_real_apply_compl hA hA_pos hA_lt
    (hind.comp ENNReal.measurable_toReal ENNReal.measurable_toReal)

/-- **Dirichlet processes on non-degenerate base measures are not completely random.** Whenever
`A` is measurable with `0 < α.real A < α.real Set.univ`, `D` is not a completely random measure
under `P`. -/
theorem IsDirichletProcess.not_isCompletelyRandomMeasure (h : IsDirichletProcess P D α)
    {A : Set X} (hA : MeasurableSet A) (hA_pos : 0 < α.real A) (hA_lt : α.real A < α.real univ) :
    ¬ IsCompletelyRandomMeasure P D := fun hcrm ↦
  h.not_indepFun_apply_compl hA hA_pos hA_lt (hcrm.indepFun hA hA.compl disjoint_compl_right)

end MarginalsAndMoments

/-! ### Distributional invariance, congruence, and pushforward coarsening -/

section InvarianceAndCoarsening
variable {Ω Ω' X Y : Type*} [MeasurableSpace Ω] [MeasurableSpace Ω']
  [MeasurableSpace X] [MeasurableSpace Y]

/-- The Giry event `{μ : Measure X | IsProbabilityMeasure μ}` is measurable. -/
theorem measurableSet_isProbabilityMeasure :
    MeasurableSet {μ : Measure X | IsProbabilityMeasure μ} := by
  have heq : {μ : Measure X | IsProbabilityMeasure μ} = {μ : Measure X | μ univ = 1} := by
    ext μ; exact ⟨fun h ↦ h.measure_univ, fun h ↦ ⟨h⟩⟩
  exact heq ▸ (Measure.measurable_coe MeasurableSet.univ) (measurableSet_singleton 1)

/-- **Distributional invariance of Dirichlet processes.** If `D` is a Dirichlet process with base
measure `α` under `P` and `D'` is measurable and identically distributed to `D`, then `D'` is also
a Dirichlet process with base measure `α` under `P'`. -/
theorem IsDirichletProcess.of_identDistrib {P : Measure Ω} {P' : Measure Ω'}
    {D : Ω → Measure X} {D' : Ω' → Measure X} {α : Measure X}
    (h : IsDirichletProcess P D α) (hD' : Measurable D') (hLaw : IdentDistrib D D' P P') :
    IsDirichletProcess P' D' α := by
  let _ : IsProbabilityMeasure P := h.isProbabilityMeasure
  let _ : IsProbabilityMeasure P' :=
    (hLaw.hasLaw (hasLaw_map h.measurable.aemeasurable)).isProbabilityMeasure
  refine ⟨inferInstance, hD', ⟨h.base_univ_ne_zero, h.base_univ_lt_top⟩,
    hLaw.ae_snd measurableSet_isProbabilityMeasure h.ae_isProbabilityMeasure, ?_, ?_⟩
  · intro B hB hαB
    exact (hLaw.comp (Measure.measurable_coe hB)).ae_snd (measurableSet_singleton 0)
      (h.ae_apply_eq_zero hB hαB)
  · intro k _ A hA hd hu hpos
    have hm : Measurable fun μ : Measure X ↦
        (EuclideanSpace.equiv (Fin k) ℝ).symm fun i ↦ μ.real (A i) :=
      (EuclideanSpace.equiv (Fin k) ℝ).symm.continuous.measurable.comp
        (Measurable.of_eval fun i ↦ ENNReal.measurable_toReal.comp (Measure.measurable_coe (hA i)))
    exact (hLaw.comp hm).hasLaw (h.hasLaw_partition_fin hA hd hu hpos)

/-- Identically distributed measurable random measures share `IsDirichletProcess`. -/
theorem IdentDistrib.isDirichletProcess_iff {P : Measure Ω} {P' : Measure Ω'}
    {D : Ω → Measure X} {D' : Ω' → Measure X} {α : Measure X}
    (hLaw : IdentDistrib D D' P P') (hD : Measurable D) (hD' : Measurable D') :
    IsDirichletProcess P D α ↔ IsDirichletProcess P' D' α :=
  ⟨fun h ↦ h.of_identDistrib hD' hLaw, fun h ↦ h.of_identDistrib hD hLaw.symm⟩

/-- **Almost-sure congruence for Dirichlet processes.** -/
theorem IsDirichletProcess.congr {P : Measure Ω} {D D' : Ω → Measure X} {α : Measure X}
    (h : IsDirichletProcess P D α) (hD' : Measurable D') (hDD' : D =ᵐ[P] D') :
    IsDirichletProcess P D' α :=
  h.of_identDistrib hD' (.of_ae_eq h.measurable.aemeasurable hDD')

/-- **Pushforward coarsening of a Dirichlet process.** Pushing a Dirichlet process `D ~ DP(α)`
forward along any measurable map `q : X → Y` yields a Dirichlet process `q_# D ~ DP(q_# α)` on `Y`.
-/
theorem IsDirichletProcess.map {P : Measure Ω} {D : Ω → Measure X} {α : Measure X}
    (h : IsDirichletProcess P D α) {q : X → Y} (hq : Measurable q) :
    IsDirichletProcess P (fun ω ↦ (D ω).map q) (α.map q) := by
  have hm : Measurable fun ω ↦ (D ω).map q := (Measure.measurable_map q hq).comp h.measurable
  have huniv : (α.map q) univ = α univ := by
    rw [Measure.map_apply hq MeasurableSet.univ, preimage_univ]
  refine ⟨h.isProbabilityMeasure, hm,
    ⟨huniv ▸ h.base_univ_ne_zero, huniv ▸ h.base_univ_lt_top⟩, ?_, ?_, ?_⟩
  · exact h.ae_isProbabilityMeasure.mono fun _ hωP ↦
      (Measure.isProbabilityMeasure_map_iff hq.aemeasurable).mpr hωP
  · intro B hB hαB
    rw [Measure.map_apply hq hB] at hαB
    filter_upwards [h.ae_apply_eq_zero (hq hB) hαB] with ω hω
    rw [Measure.map_apply hq hB, hω]
  · intro k _ B hB hd hu hpos
    have hpre_base (i : Fin k) : (α.map q).real (B i) = α.real (q ⁻¹' B i) :=
      map_measureReal_apply hq (hB i)
    have hlaw := h.hasLaw_partition_fin (fun i ↦ hq (hB i))
      (fun i j hij ↦ (hd hij).preimage q) (by rw [← preimage_iUnion, hu, preimage_univ])
      (fun i ↦ (hpre_base i) ▸ hpos i)
    simp_rw [← hpre_base] at hlaw
    refine hlaw.congr (.of_forall fun ω ↦ ?_)
    ext i; change ((D ω).map q).real (B i) = (D ω).real (q ⁻¹' B i)
    exact map_measureReal_apply hq (hB i)

end InvarianceAndCoarsening
end ProbabilityTheory

/-! ### Finite-dimensional stick addition and Ferguson--Sethuraman Beta atom-mixture conjugacy -/

namespace TauCeti.Probability
section StickAdd
variable {ι : Type*}

/-- Single-step affine stick addition on `EuclideanSpace ℝ ι`: allocate weight `z.1` to coordinate
`i₀` and rescale the vector `z.2` by `1 - z.1`. -/
def dirichletStickAdd [DecidableEq ι] (i₀ : ι) (z : ℝ × EuclideanSpace ℝ ι) :
    EuclideanSpace ℝ ι :=
  (EuclideanSpace.equiv ι ℝ).symm fun i ↦ z.1 * (if i = i₀ then 1 else 0) + (1 - z.1) * z.2 i

/-- Defining equation for `dirichletStickAdd`. -/
theorem dirichletStickAdd_def [DecidableEq ι] (i₀ : ι) (z : ℝ × EuclideanSpace ℝ ι) :
    dirichletStickAdd i₀ z = (EuclideanSpace.equiv ι ℝ).symm fun i ↦
      z.1 * (if i = i₀ then 1 else 0) + (1 - z.1) * z.2 i := rfl

/-- Coordinate evaluation formula for `dirichletStickAdd`. -/
@[simp, grind =]
theorem dirichletStickAdd_apply [DecidableEq ι] (i₀ : ι) (z : ℝ × EuclideanSpace ℝ ι) (i : ι) :
    dirichletStickAdd i₀ z i = z.1 * (if i = i₀ then 1 else 0) + (1 - z.1) * z.2 i := rfl

/-- The stick-addition map `dirichletStickAdd i₀` is measurable. -/
@[fun_prop]
theorem measurable_dirichletStickAdd [Finite ι] [DecidableEq ι] (i₀ : ι) :
    Measurable (dirichletStickAdd i₀) := by
  let _ := Fintype.ofFinite ι
  rw [funext (dirichletStickAdd_def i₀)]
  exact (EuclideanSpace.equiv ι ℝ).symm.continuous.measurable.comp
    (Measurable.of_eval fun i ↦ by fun_prop)

/-- **Gamma--Beta--Dirichlet stick-addition law.** Pushing `(betaMeasure 1 (∑ i, a i)).prod
(dirichletMeasure a)` forward along `dirichletStickAdd i₀` yields
`dirichletMeasure (fun i ↦ a i + if i = i₀ then 1 else 0)`. -/
theorem map_dirichletStickAdd_prod_betaMeasure_dirichletMeasure [Fintype ι] [DecidableEq ι]
    {a : ι → ℝ} (ha : ∀ i, 0 < a i) (i₀ : ι) :
    ((betaMeasure 1 (∑ i, a i)).prod (dirichletMeasure a)).map (dirichletStickAdd i₀) =
      dirichletMeasure (fun i ↦ a i + if i = i₀ then 1 else 0) := by
  let _ : Nonempty ι := ⟨i₀⟩
  have hb : ∀ o : Option ι, 0 < Option.elim o 1 a := fun o ↦ Option.casesOn o one_pos ha
  have h1 : ((betaMeasure 1 (∑ i, a i)).prod (dirichletMeasure a)).map dirichletStickInsert =
      dirichletMeasure (fun o : Option ι ↦ Option.elim o 1 a) :=
    map_dirichletStickInsert_prod_betaMeasure_dirichletMeasure (a := fun o ↦ Option.elim o 1 a) hb
  have h2 := map_euclideanFiberSum_dirichletMeasure
    (f := fun o : Option ι ↦ Option.elim o i₀ fun i ↦ i) (fun i ↦ ⟨some i, rfl⟩) hb
  rw [show (fun j ↦ ∑ o : Option ι with Option.elim o i₀ (fun i ↦ i) = j, Option.elim o 1 a) =
      fun j ↦ a j + if j = i₀ then 1 else 0 by
    funext j; rw [Finset.sum_filter, Fintype.sum_option]
    change (if i₀ = j then 1 else 0) + (∑ i : ι, if i = j then a i else 0) =
      a j + if j = i₀ then 1 else 0
    rw [Finset.sum_ite_eq' Finset.univ j a, ite_eq_left (Finset.mem_univ j), add_comm]
    by_cases hj : j = i₀ <;> simp [hj, Ne.symm]] at h2
  rw [← h2, ← h1, Measure.map_map (measurable_euclideanFiberSum _) measurable_dirichletStickInsert]
  congr 1; funext z; ext j
  rw [dirichletStickAdd_apply, Function.comp_apply]
  change z.1 * (if j = i₀ then 1 else 0) + (1 - z.1) * z.2 j =
    euclideanFiberSum (fun o : Option ι ↦ Option.elim o i₀ fun i ↦ i) (dirichletStickInsert z) j
  rw [euclideanFiberSum_apply, Finset.sum_filter, Fintype.sum_option]
  change z.1 * (if j = i₀ then 1 else 0) + (1 - z.1) * z.2 j =
    (if i₀ = j then dirichletStickInsert z none else 0) +
      ∑ i : ι, if i = j then dirichletStickInsert z (some i) else 0
  simp only [dirichletStickInsert_none, dirichletStickInsert_some]
  rw [Finset.sum_ite_eq' Finset.univ j fun i ↦ (1 - z.1) * z.2 i, ite_eq_left (Finset.mem_univ j)]
  by_cases hj : j = i₀ <;> simp [hj, Ne.symm]

end StickAdd
end TauCeti.Probability

namespace ProbabilityTheory
section Conjugacy

/-- Random-variable form of the Gamma--Beta--Dirichlet stick-addition law. -/
theorem IndepFun.hasLaw_dirichletStickAdd {Ω ι : Type*} [MeasurableSpace Ω]
    [Fintype ι] [DecidableEq ι] {P : Measure Ω} {W : Ω → ℝ} {Y : Ω → EuclideanSpace ℝ ι}
    {a : ι → ℝ} (hWY : IndepFun W Y P) (ha : ∀ i, 0 < a i) (i₀ : ι)
    (hW : HasLaw W (betaMeasure 1 (∑ i, a i)) P) (hY : HasLaw Y (dirichletMeasure a) P) :
    HasLaw (fun ω ↦ dirichletStickAdd i₀ (W ω, Y ω))
      (dirichletMeasure fun i ↦ a i + if i = i₀ then 1 else 0) P := by
  let _ : Nonempty ι := ⟨i₀⟩
  let _ := isProbabilityMeasureBeta one_pos (Finset.sum_pos (fun i _ ↦ ha i) Finset.univ_nonempty)
  let _ : IsProbabilityMeasure P := hW.isProbabilityMeasure
  exact (⟨(measurable_dirichletStickAdd i₀).aemeasurable,
    map_dirichletStickAdd_prod_betaMeasure_dirichletMeasure ha i₀⟩ :
      HasLaw _ _ _).comp (hWY.hasLaw_prod hW hY)

variable {Ω X : Type*} [MeasurableSpace Ω] [MeasurableSpace X]

/-- Under `W ~ Beta(a, b)`, the `unitInterval`-clamped atom mixture agrees almost surely with the
unclamped combination `ENNReal.ofReal (W ω) • δ_{x₀} + ENNReal.ofReal (1 - W ω) • D ω`. -/
theorem ae_atomMixture_projIcc_eq_of_hasLaw_betaMeasure {P : Measure Ω}
    (D : Ω → Measure X) (x₀ : X) {W : Ω → ℝ} {a b : ℝ} (hW : HasLaw W (betaMeasure a b) P) :
    (fun ω ↦ (D ω).atomMixture x₀ (Set.projIcc (0 : ℝ) 1 zero_le_one (W ω))) =ᵐ[P]
      fun ω ↦ ENNReal.ofReal (W ω) • Measure.dirac x₀ + ENNReal.ofReal (1 - W ω) • D ω := by
  filter_upwards [(ae_map_iff hW.aemeasurable measurableSet_Ioo).mp
    (hW.map_eq ▸ ae_mem_Ioo_betaMeasure a b)] with ω hω
  rw [Measure.atomMixture_def, Set.projIcc_of_mem zero_le_one ⟨hω.1.le, hω.2.le⟩]

private lemma measurable_real_eval_vec {ι : Type*} [Finite ι] {A : ι → Set X}
    (hA : ∀ i, MeasurableSet (A i)) :
    Measurable fun μ : Measure X ↦ (EuclideanSpace.equiv ι ℝ).symm fun i ↦ μ.real (A i) := by
  let _ := Fintype.ofFinite ι
  exact (EuclideanSpace.equiv ι ℝ).symm.continuous.measurable.comp
    (Measurable.of_eval fun i ↦ ENNReal.measurable_toReal.comp (Measure.measurable_coe (hA i)))

private lemma hasLaw_partition_atomMixture_null_cell {P : Measure Ω} {D : Ω → Measure X}
    {α : Measure X} (h : IsDirichletProcess P D α) {x₀ : X} {W : Ω → ℝ}
    (hind : IndepFun W D P) (hW : HasLaw W (betaMeasure 1 (α.real univ)) P)
    (hW_mem : ∀ᵐ ω ∂P, W ω ∈ Ioo (0 : ℝ) 1) {k : ℕ} {A : Fin k → Set X}
    (hA : ∀ i, MeasurableSet (A i)) (hd : Pairwise (Disjoint on A))
    (hu : (⋃ i, A i) = univ) {i₀ : Fin k} (hx₀_iff : ∀ i, x₀ ∈ A i ↔ i = i₀)
    (hbase_cell : ∀ i, (α + Measure.dirac x₀).real (A i) = α.real (A i) + if i = i₀ then 1 else 0)
    (hsum_α : ∑ i : Fin k, α.real (A i) = α.real univ)
    (hpos : ∀ i, 0 < (α + Measure.dirac x₀).real (A i)) (ha₀_eq : α.real (A i₀) = 0) :
    HasLaw (fun ω ↦ (EuclideanSpace.equiv (Fin k) ℝ).symm fun i ↦
        ((D ω).atomMixture x₀ (Set.projIcc (0 : ℝ) 1 zero_le_one (W ω))).real (A i))
      (dirichletMeasure fun i ↦ (α + Measure.dirac x₀).real (A i)) P := by
  let _ : IsProbabilityMeasure P := h.isProbabilityMeasure
  let _ : IsFiniteMeasure α := h.isFiniteMeasure_base
  let J := {j : Fin k // j ≠ i₀}
  have hJ_nonempty : Nonempty J := by
    by_contra hJ; rw [not_nonempty_iff] at hJ
    have hsum0 : ∑ i : Fin k, α.real (A i) = α.real (A i₀) :=
      Finset.sum_eq_single i₀ (fun j _ hj ↦ isEmptyElim (⟨j, hj⟩ : J)) (by simp)
    linarith [hsum_α, hsum0, ha₀_eq, h.real_univ_pos]
  let j₁ : J := Classical.arbitrary J
  let B : J → Set X := fun j ↦ if j = j₁ then A j.val ∪ A i₀ else A j.val
  have hB_meas (j : J) : MeasurableSet (B j) := by
    dsimp only [B]; split_ifs; exacts [(hA j.val).union (hA i₀), hA j.val]
  have hB_disj : Pairwise (Disjoint on B) := fun j₂ j₃ hj ↦ by
    dsimp only [B, Function.onFun]; split_ifs with h2 h3 h3
    exacts [False.elim (hj (h2.trans h3.symm)),
      Disjoint.union_left (hd (Subtype.val_injective.ne hj)) (hd j₃.property.symm),
      Disjoint.union_right (hd (Subtype.val_injective.ne hj)) (hd j₂.property),
      hd (Subtype.val_injective.ne hj)]
  have hB_univ : (⋃ j : J, B j) = univ := eq_univ_iff_forall.mpr fun x ↦ by
    obtain ⟨i, hxi⟩ := mem_iUnion.mp (hu.symm ▸ mem_univ x)
    by_cases hi : i = i₀
    · exact mem_iUnion.mpr ⟨j₁, by simp [B, hi ▸ hxi]⟩
    · refine mem_iUnion.mpr ⟨⟨i, hi⟩, ?_⟩; dsimp only [B]; split_ifs; exacts [Or.inl hxi, hxi]
  have hB_base (j : J) : α.real (B j) = α.real (A j.val) := by
    dsimp only [B]; split_ifs
    exacts [by rw [measureReal_union (hd j.property) (hA i₀), ha₀_eq, add_zero], rfl]
  have ha_J (j : J) : 0 < α.real (A j.val) := by
    have hbj := hpos j.val; rwa [hbase_cell j.val, ite_eq_right j.property, add_zero] at hbj
  have hZB_law : HasLaw (fun ω ↦ (EuclideanSpace.equiv J ℝ).symm fun j ↦ (D ω).real (B j))
      (dirichletMeasure fun j : J ↦ α.real (A j.val)) P := by
    simpa only [hB_base] using h.hasLaw_partition hB_meas hB_disj hB_univ
      (fun j ↦ (hB_base j).symm ▸ ha_J j)
  let YJ : Ω → EuclideanSpace ℝ J :=
    fun ω ↦ (EuclideanSpace.equiv J ℝ).symm fun j ↦ (D ω).real (A j.val)
  have hD_null : ∀ᵐ ω ∂P, D ω (A i₀) = 0 :=
    h.ae_apply_eq_zero (hA i₀) ((measureReal_eq_zero_iff (measure_ne_top α _)).mp ha₀_eq)
  have hYJ_eq : YJ =ᵐ[P] fun ω ↦ (EuclideanSpace.equiv J ℝ).symm fun j ↦ (D ω).real (B j) := by
    filter_upwards [hD_null, h.ae_isProbabilityMeasure] with ω hω0 hωP
    let _ : IsProbabilityMeasure (D ω) := hωP
    ext j; change (D ω).real (A j.val) = (D ω).real (if j = j₁ then A j.val ∪ A i₀ else A j.val)
    split_ifs; exacts [by rw [measureReal_union (hd j.property) (hA i₀), measureReal_def (D ω)
        (A i₀),
      hω0, ENNReal.toReal_zero, add_zero], rfl]
  let bOpt : Option J → ℝ := fun o ↦ Option.elim o 1 fun j ↦ α.real (A j.val)
  have hbOpt : ∀ o : Option J, 0 < bOpt o := fun o ↦ Option.casesOn o one_pos ha_J
  have hW_opt : HasLaw W (betaMeasure (bOpt none) (∑ j : J, bOpt (some j))) P := by
    change HasLaw W (betaMeasure 1 (∑ j : J, α.real (A j.val))) P
    rwa [← Finset.sum_subtype (Finset.univ.erase i₀) (fun x ↦ Finset.mem_erase.trans
      (and_iff_left (Finset.mem_univ x))) fun i ↦ α.real (A i),
      ← zero_add (∑ x ∈ Finset.univ.erase i₀, α.real (A x)), ← ha₀_eq,
      Finset.add_sum_erase _ (fun i ↦ α.real (A i)) (Finset.mem_univ i₀), hsum_α]
  have hstick_opt :=
    (hind.comp measurable_id (measurable_real_eval_vec fun j : J ↦ hA j.val))
      |>.hasLaw_dirichletStickInsert hbOpt hW_opt (hZB_law.congr hYJ_eq)
  let eOpt : Option J ≃ Fin k :=
    ⟨fun o ↦ Option.elim o i₀ Subtype.val, fun i ↦ if hi : i = i₀ then none else some ⟨i, hi⟩,
      fun o ↦ by cases o with | none => simp | some j => simp [j.property],
      fun i ↦ by by_cases hi : i = i₀ <;> simp [hi]⟩
  have hre_opt := map_reindex_dirichletMeasure (e := eOpt) (a := bOpt)
  rw [show bOpt ∘ eOpt.symm = fun i ↦ (α + Measure.dirac x₀).real (A i) by
    funext i; rw [Function.comp_apply, hbase_cell i]
    by_cases hi : i = i₀ <;> simp [eOpt, bOpt, hi, ha₀_eq]] at hre_opt
  have hmap_re : HasLaw (LinearIsometryEquiv.piLpCongrLeft 2 ℝ ℝ eOpt)
      (dirichletMeasure fun i ↦ (α + Measure.dirac x₀).real (A i)) (dirichletMeasure bOpt) :=
    ⟨(LinearIsometryEquiv.piLpCongrLeft 2 ℝ ℝ eOpt).continuous.measurable.aemeasurable, hre_opt⟩
  refine (hmap_re.comp hstick_opt).congr ?_
  filter_upwards [hW_mem, h.ae_isProbabilityMeasure, hD_null] with ω hωW hωP hω0
  let _ : IsProbabilityMeasure (D ω) := hωP
  ext i
  change ((D ω).atomMixture x₀ (Set.projIcc (0 : ℝ) 1 zero_le_one (W ω))).real (A i) =
    (LinearIsometryEquiv.piLpCongrLeft 2 ℝ ℝ eOpt (dirichletStickInsert (W ω, YJ ω))) i
  rw [LinearIsometryEquiv.piLpCongrLeft_apply, Measure.atomMixture_real_apply (D ω) x₀ _ (hA i),
    Set.projIcc_of_mem zero_le_one ⟨hωW.1.le, hωW.2.le⟩]
  by_cases hi : i = i₀ <;> simp [eOpt, hi, hx₀_iff, measureReal_def, hω0, YJ]

private lemma hasLaw_partition_atomMixture_projIcc {P : Measure Ω} {D : Ω → Measure X}
    {α : Measure X} (h : IsDirichletProcess P D α) (x₀ : X) {W : Ω → ℝ}
    (hind : IndepFun W D P) (hW : HasLaw W (betaMeasure 1 (α.real univ)) P)
    {k : ℕ} [NeZero k] {A : Fin k → Set X} (hA : ∀ i, MeasurableSet (A i))
    (hd : Pairwise (Disjoint on A)) (hu : (⋃ i, A i) = univ)
    (hpos : ∀ i, 0 < (α + Measure.dirac x₀).real (A i)) :
    HasLaw (fun ω ↦ (EuclideanSpace.equiv (Fin k) ℝ).symm fun i ↦
        ((D ω).atomMixture x₀ (Set.projIcc (0 : ℝ) 1 zero_le_one (W ω))).real (A i))
      (dirichletMeasure fun i ↦ (α + Measure.dirac x₀).real (A i)) P := by
  let _ : IsProbabilityMeasure P := h.isProbabilityMeasure
  let _ : IsFiniteMeasure α := h.isFiniteMeasure_base
  have hW_mem : ∀ᵐ ω ∂P, W ω ∈ Ioo (0 : ℝ) 1 :=
    (ae_map_iff hW.aemeasurable measurableSet_Ioo).mp
      (hW.map_eq ▸ ae_mem_Ioo_betaMeasure 1 (α.real univ))
  obtain ⟨i₀, hi₀⟩ := mem_iUnion.mp (hu.symm ▸ mem_univ x₀)
  have hx₀_iff (i : Fin k) : x₀ ∈ A i ↔ i = i₀ :=
    ⟨fun hx ↦ by_contra fun hne ↦ Set.disjoint_left.mp (hd hne) hx hi₀, fun heq ↦ heq ▸ hi₀⟩
  have hbase_cell (i : Fin k) :
      (α + Measure.dirac x₀).real (A i) = α.real (A i) + if i = i₀ then 1 else 0 := by
    rw [measureReal_add_apply (measure_ne_top α (A i)) (measure_ne_top _ (A i))]; congr 1
    by_cases hi : i = i₀ <;> simp [hi, measureReal_def, Measure.dirac_apply' _ (hA i), hx₀_iff]
  have hsum_α : ∑ i : Fin k, α.real (A i) = α.real univ := by
    rw [← hu, measureReal_iUnion_fintype hd hA (fun i ↦ measure_ne_top α (A i))]
  by_cases ha₀ : 0 < α.real (A i₀)
  · have ha_all (i : Fin k) : 0 < α.real (A i) := by
      by_cases hi : i = i₀
      · exact hi ▸ ha₀
      · have hbi := hpos i; rwa [hbase_cell i, ite_eq_right hi, add_zero] at hbi
    let Y : Ω → EuclideanSpace ℝ (Fin k) :=
      fun ω ↦ (EuclideanSpace.equiv (Fin k) ℝ).symm fun i ↦ (D ω).real (A i)
    have hcomp := (hind.comp measurable_id (measurable_real_eval_vec hA)).hasLaw_dirichletStickAdd
      ha_all i₀ (hsum_α.symm ▸ hW) (h.hasLaw_partition_fin hA hd hu ha_all)
    simp_rw [← hbase_cell] at hcomp
    refine hcomp.congr ?_
    filter_upwards [hW_mem, h.ae_isProbabilityMeasure] with ω hωW hωP
    let _ : IsProbabilityMeasure (D ω) := hωP
    ext i
    change ((D ω).atomMixture x₀ (Set.projIcc (0 : ℝ) 1 zero_le_one (W ω))).real (A i) =
      dirichletStickAdd i₀ (W ω, Y ω) i
    rw [dirichletStickAdd_apply, Measure.atomMixture_real_apply (D ω) x₀ _ (hA i),
      Set.projIcc_of_mem zero_le_one ⟨hωW.1.le, hωW.2.le⟩]
    by_cases hi : i = i₀ <;> simp [hi, hx₀_iff, Y]
  · exact hasLaw_partition_atomMixture_null_cell h hind hW hW_mem hA hd hu hx₀_iff hbase_cell
      hsum_α hpos (le_antisymm (not_lt.mp ha₀) measureReal_nonneg)

/-- **Ferguson--Sethuraman Beta atom-mixture conjugacy.** If `D ~ DP(α)` under `P`, `x₀ : X`, and
`W : Ω → ℝ` is measurable and independent of `D` with `W ~ Beta(1, α.real Set.univ)`, then the
random atom-mixture `ω ↦ (D ω).atomMixture x₀ (Set.projIcc 0 1 zero_le_one (W ω))` is a Dirichlet
process with updated base measure `α + Measure.dirac x₀`. -/
theorem IsDirichletProcess.atomMixture_projIcc {P : Measure Ω} {D : Ω → Measure X}
    {α : Measure X} (h : IsDirichletProcess P D α) (x₀ : X) {W : Ω → ℝ}
    (hW_meas : Measurable W) (hind : IndepFun W D P)
    (hW : HasLaw W (betaMeasure 1 (α.real univ)) P) :
    IsDirichletProcess P
      (fun ω ↦ (D ω).atomMixture x₀ (Set.projIcc (0 : ℝ) 1 zero_le_one (W ω)))
      (α + Measure.dirac x₀) := by
  let _ : IsFiniteMeasure α := h.isFiniteMeasure_base
  have hm : Measurable fun ω ↦
      (D ω).atomMixture x₀ (Set.projIcc (0 : ℝ) 1 zero_le_one (W ω)) :=
    Measure.measurable_atomMixture h.measurable measurable_const
      (continuous_projIcc.measurable.comp hW_meas)
  have hbase_fin : (α + Measure.dirac x₀) univ < ∞ := by
    rw [add_apply, Measure.dirac_apply_of_mem (mem_univ x₀)]
    exact ENNReal.add_lt_top.mpr ⟨h.base_univ_lt_top, ENNReal.one_lt_top⟩
  refine ⟨h.isProbabilityMeasure, hm, ⟨by simp, hbase_fin⟩, ?_, ?_, ?_⟩
  · exact h.ae_isProbabilityMeasure.mono fun ω hωP ↦ by
      let _ := hωP; exact Measure.isProbabilityMeasure_atomMixture (D ω) x₀ _
  · intro B hB hnull
    rw [add_apply, add_eq_zero] at hnull
    have hnot : x₀ ∉ B := fun hx ↦ one_ne_zero ((Measure.dirac_apply_of_mem hx).symm.trans hnull.2)
    filter_upwards [h.ae_apply_eq_zero hB hnull.1] with ω hω0
    simp [Measure.atomMixture_apply _ _ _ hB, hnot, hω0]
  · intro k _ A hA hd hu hpos
    exact hasLaw_partition_atomMixture_projIcc h x₀ hind hW hA hd hu hpos

end Conjugacy

/-! ### Domain-authentic positive and negative witnesses on `ℝ` -/

section Witnesses

/-- Random two-atom measure on `ℝ` placing weights `x 0` and `x 1` at `0` and `1`. -/
def twoAtomDirichletMap (x : EuclideanSpace ℝ (Fin 2)) : Measure ℝ :=
  ENNReal.ofReal (x 0) • Measure.dirac (0 : ℝ) + ENNReal.ofReal (x 1) • Measure.dirac (1 : ℝ)

/-- Defining equation for `twoAtomDirichletMap`. -/
theorem twoAtomDirichletMap_def (x : EuclideanSpace ℝ (Fin 2)) :
    twoAtomDirichletMap x = ENNReal.ofReal (x 0) • Measure.dirac (0 : ℝ) +
      ENNReal.ofReal (x 1) • Measure.dirac (1 : ℝ) := rfl

/-- Evaluation of `twoAtomDirichletMap x` on a measurable set `s`. -/
@[simp, grind =]
theorem twoAtomDirichletMap_apply (x : EuclideanSpace ℝ (Fin 2)) {s : Set ℝ}
    (hs : MeasurableSet s) :
    twoAtomDirichletMap x s = ENNReal.ofReal (x 0) * s.indicator 1 (0 : ℝ) +
      ENNReal.ofReal (x 1) * s.indicator 1 (1 : ℝ) := by
  simp [twoAtomDirichletMap_def, add_apply, smul_apply, smul_eq_mul, Measure.dirac_apply' _ hs]

/-- Two-atom base measure `ENNReal.ofReal a₀ • δ_0 + ENNReal.ofReal a₁ • δ_1` on `ℝ`. -/
def twoAtomBaseMeasure (a₀ a₁ : ℝ) : Measure ℝ :=
  ENNReal.ofReal a₀ • Measure.dirac (0 : ℝ) + ENNReal.ofReal a₁ • Measure.dirac (1 : ℝ)

/-- Defining equation for `twoAtomBaseMeasure`. -/
theorem twoAtomBaseMeasure_def (a₀ a₁ : ℝ) :
    twoAtomBaseMeasure a₀ a₁ = ENNReal.ofReal a₀ • Measure.dirac (0 : ℝ) +
      ENNReal.ofReal a₁ • Measure.dirac (1 : ℝ) := rfl

/-- Evaluation of `twoAtomBaseMeasure a₀ a₁` on a measurable set `s`. -/
@[simp, grind =]
theorem twoAtomBaseMeasure_apply (a₀ a₁ : ℝ) {s : Set ℝ} (hs : MeasurableSet s) :
    twoAtomBaseMeasure a₀ a₁ s =
      ENNReal.ofReal a₀ * s.indicator 1 (0 : ℝ) + ENNReal.ofReal a₁ * s.indicator 1 (1 : ℝ) := by
  simp [twoAtomBaseMeasure_def, add_apply, smul_apply, smul_eq_mul, Measure.dirac_apply' _ hs]

private lemma twoAtom_weighted_sum_apply {w₀ w₁ : ℝ} (hw₀ : 0 ≤ w₀) (hw₁ : 0 ≤ w₁)
    {k : ℕ} {A : Fin k → Set ℝ} {i₀ i₁ i : Fin k}
    (h0_iff : (0 : ℝ) ∈ A i ↔ i₀ = i) (h1_iff : (1 : ℝ) ∈ A i ↔ i₁ = i) :
    (ENNReal.ofReal w₀ * (A i).indicator 1 (0 : ℝ) +
        ENNReal.ofReal w₁ * (A i).indicator 1 (1 : ℝ)).toReal =
      ∑ j : Fin 2 with (![i₀, i₁] : Fin 2 → Fin k) j = i, (![w₀, w₁] : Fin 2 → ℝ) j := by
  classical
  rw [Finset.sum_filter, Fin.sum_univ_two]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one]
  by_cases hc0 : i₀ = i <;> by_cases hc1 : i₁ = i <;>
    simp [hc0, hc1, h0_iff, h1_iff, ← ENNReal.ofReal_add hw₀ hw₁,
      ENNReal.toReal_ofReal, hw₀, hw₁, add_nonneg hw₀ hw₁]

/-- **Explicit positive witness on `ℝ`.** Pushing `dirichletMeasure ![a₀, a₁]` (`a₀, a₁ > 0`) on
`EuclideanSpace ℝ (Fin 2)` forward along `twoAtomDirichletMap` yields a Dirichlet process on `ℝ`
with base measure `twoAtomBaseMeasure a₀ a₁`. -/
theorem isDirichletProcess_twoAtomDirichletMap {a₀ a₁ : ℝ} (h0 : 0 < a₀) (h1 : 0 < a₁) :
    IsDirichletProcess (dirichletMeasure ![a₀, a₁]) twoAtomDirichletMap
      (twoAtomBaseMeasure a₀ a₁) := by
  classical
  have ha : ∀ j : Fin 2, 0 < (![a₀, a₁] : Fin 2 → ℝ) j := Fin.forall_fin_two.mpr ⟨h0, h1⟩
  let _ : IsProbabilityMeasure (dirichletMeasure ![a₀, a₁]) :=
    isProbabilityMeasure_dirichletMeasure ha
  have hm : Measurable twoAtomDirichletMap := Measure.measurable_measure.mpr fun s hs ↦ by
    simp_rw [twoAtomDirichletMap_apply _ hs]
    have hproj0 := (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).continuous.measurable
    have hproj1 := (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).continuous.measurable
    fun_prop
  have huniv : twoAtomBaseMeasure a₀ a₁ univ = ENNReal.ofReal (a₀ + a₁) := by
    simp [twoAtomBaseMeasure_apply _ _ MeasurableSet.univ, ENNReal.ofReal_add h0.le h1.le]
  refine ⟨inferInstance, hm,
    ⟨huniv ▸ (ENNReal.ofReal_pos.mpr (add_pos h0 h1)).ne', huniv ▸ ENNReal.ofReal_lt_top⟩,
    ?_, ?_, ?_⟩
  · filter_upwards [ae_pos_dirichletMeasure (a := ![a₀, a₁]),
      ae_sum_eq_one_dirichletMeasure (a := ![a₀, a₁])] with x hx hsum
    rw [Fin.sum_univ_two] at hsum
    exact ⟨by simp [twoAtomDirichletMap_apply _ MeasurableSet.univ,
      ← ENNReal.ofReal_add (hx 0).le (hx 1).le, hsum]⟩
  · intro B hB hαB
    rw [twoAtomBaseMeasure_apply _ _ hB, add_eq_zero] at hαB
    exact .of_forall fun x ↦ by simp [twoAtomDirichletMap_apply _ hB,
      show (0 : ℝ) ∉ B from fun hm0 ↦ (ENNReal.ofReal_pos.mpr h0).ne' (by simpa [hm0] using hαB.1),
      show (1 : ℝ) ∉ B from fun hm1 ↦ (ENNReal.ofReal_pos.mpr h1).ne' (by simpa [hm1] using hαB.2)]
  · intro k _ A hA hd hu hpos
    obtain ⟨i₀, hi₀⟩ := mem_iUnion.mp (hu.symm ▸ mem_univ (0 : ℝ))
    obtain ⟨i₁, hi₁⟩ := mem_iUnion.mp (hu.symm ▸ mem_univ (1 : ℝ))
    let f : Fin 2 → Fin k := ![i₀, i₁]
    have h0_iff (i : Fin k) : (0 : ℝ) ∈ A i ↔ i₀ = i :=
      ⟨fun h ↦ by_contra fun hne ↦ Set.disjoint_left.mp (hd hne) hi₀ h, fun h ↦ h ▸ hi₀⟩
    have h1_iff (i : Fin k) : (1 : ℝ) ∈ A i ↔ i₁ = i :=
      ⟨fun h ↦ by_contra fun hne ↦ Set.disjoint_left.mp (hd hne) hi₁ h, fun h ↦ h ▸ hi₁⟩
    have hf : Surjective f := fun i ↦ by
      by_contra hni; push Not at hni
      exact (hpos i).ne' (by simp [measureReal_def, twoAtomBaseMeasure_apply _ _ (hA i),
        mt (h0_iff i).mp (hni 0), mt (h1_iff i).mp (hni 1)])
    have hlaw_agg : HasLaw (euclideanFiberSum f)
        (dirichletMeasure fun i ↦ (twoAtomBaseMeasure a₀ a₁).real (A i))
        (dirichletMeasure ![a₀, a₁]) := by
      rw [show (fun i ↦ (twoAtomBaseMeasure a₀ a₁).real (A i)) =
          fun i ↦ ∑ j : Fin 2 with f j = i, (![a₀, a₁] : Fin 2 → ℝ) j by
        funext i; rw [measureReal_def, twoAtomBaseMeasure_apply _ _ (hA i)]
        exact twoAtom_weighted_sum_apply h0.le h1.le (h0_iff i) (h1_iff i)]
      exact ⟨(measurable_euclideanFiberSum f).aemeasurable,
        map_euclideanFiberSum_dirichletMeasure hf ha⟩
    refine hlaw_agg.congr ?_
    filter_upwards [ae_pos_dirichletMeasure (a := ![a₀, a₁])] with x hx
    ext i; change (twoAtomDirichletMap x).real (A i) = euclideanFiberSum f x i
    rw [measureReal_def, twoAtomDirichletMap_apply _ (hA i), euclideanFiberSum_apply,
      twoAtom_weighted_sum_apply (hx 0).le (hx 1).le (h0_iff i) (h1_iff i)]
    exact Finset.sum_congr rfl fun j _ ↦ by fin_cases j <;> rfl

/-- **Explicit negative witness on `ℝ`.** For any probability measure `P` on `ℝ`, the constant
random probability measure `fun _ ↦ volume.restrict (Icc 0 1)` is not a Dirichlet process with base
measure `volume.restrict (Icc 0 1)`. -/
theorem not_isDirichletProcess_const_restrict_Icc_volume (P : Measure ℝ) [IsProbabilityMeasure P] :
    ¬ IsDirichletProcess P (fun _ : ℝ ↦ volume.restrict (Icc (0 : ℝ) 1))
        (volume.restrict (Icc (0 : ℝ) 1)) := by
  intro h
  let α : Measure ℝ := volume.restrict (Icc (0 : ℝ) 1)
  let A : Set ℝ := Icc (0 : ℝ) (1 / 2)
  have hα_univ : α.real univ = 1 := by
    change (volume.restrict (Icc (0 : ℝ) 1)).real univ = 1
    rw [measureReal_restrict_apply_univ, Real.volume_real_Icc_of_le zero_le_one, sub_zero]
  have hα_A : α.real A = 1 / 2 := by
    change (volume.restrict (Icc (0 : ℝ) 1)).real A = 1 / 2
    rw [measureReal_restrict_apply measurableSet_Icc,
      inter_eq_left.mpr (Icc_subset_Icc_right (by norm_num)),
      Real.volume_real_Icc_of_le (by norm_num : (0 : ℝ) ≤ 1 / 2), sub_zero]
  have hvar := h.variance_real_apply (A := A) measurableSet_Icc
  have hconst : Var[fun _ : ℝ ↦ α.real A; P] = 0 := by
    rw [variance_eq_integral aemeasurable_const]; simp
  rw [hconst, hα_univ, hα_A] at hvar
  norm_num at hvar

end Witnesses
end ProbabilityTheory
