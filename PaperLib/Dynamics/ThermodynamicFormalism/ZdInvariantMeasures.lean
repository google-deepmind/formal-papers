module

public import PaperLib.Dynamics.Ergodic.GroupSystem
public import PaperLib.Dynamics.SymbolicDynamics.ZdEntropy
public import PaperLib.Topology.FixedPoint.ProbabilityMeasure
public import Mathlib.Analysis.Convex.Extreme
public import Mathlib.MeasureTheory.Measure.ProbabilityMeasure
public import Mathlib.Topology.Semicontinuity.Basic

import Mathlib.Analysis.Convex.KreinMilman
import Mathlib.MeasureTheory.Constructions.BorelSpace.Basic
import Mathlib.MeasureTheory.Measure.Portmanteau
import Mathlib.MeasureTheory.Measure.Prokhorov
import Mathlib.Topology.Metrizable.Urysohn

/-!
# Shift-Invariant Measures, Ergodic Extreme Points, and MMEs on $\mathbb{Z}^d$-Subshifts

This module develops the weak-$*$ topological, convex-analytic, and ergodic theory of
$\mathbb{Z}^d$-shift-invariant Borel probability measures on a finite-alphabet full shift
$X = A^{\mathbb{Z}^d}$ and its subshifts $X_0 \subseteq X$:

1. **Continuity of cylinder measures & USC of entropy**: clopenness of box cylinders implies
   weak-$*$ continuity of $\mu \mapsto \mu([w])$ and $\mu \mapsto H_\mu(\mathcal{P}_\Lambda)$,
   hence upper semi-continuity of the measure-theoretic entropy `zdMeasureEntropy` on
   `ProbabilityMeasure ((Fin d → ℤ) → A)`.
2. **Shift-invariant probability measures**: `Dynamics.zdInvariantProb` and
   `Dynamics.zdInvariantProbOn`, weak-$*$ closedness and compactness (Prokhorov / Portmanteau),
   and $\mathbb{R}_{\ge 0}$ / weak-$*$ convexity.
3. **Ergodic measures & Krein–Milman on faces**: `Dynamics.IsZdShiftErgodic` (bridged to
   `MeasureTheory.IsFamilyErgodic`), extreme-point characterization under
   `ProbabilityMeasure.toWeakDualBCF`, existence of ergodic points in every nonempty compact face,
   and closed-convex containment from ergodic points via Krein–Milman.
4. **Box-average Krylov–Bogoliubov measures**: `Dynamics.zdBoxAvgMeasure`, integral identity,
   support preservation on subshifts, weak-$*$ cluster-point shift-invariance, and nonemptiness
   of `zdInvariantProbOn X₀`.
5. **Misiurewicz existence of measures of maximal entropy**: every nonempty $\mathbb{Z}^d$-subshift
   $X_0$ carries a shift-invariant probability measure $\mu$ supported on $X_0$ with
   $\mathrm{zdMeasureEntropy}(\mu) = \mathrm{zdTopEntropy}(X_0)$.

## Main declarations

* `Dynamics.continuous_zdShift`, `Dynamics.measurable_zdShift`, `Dynamics.isClopen_boxCylinder`,
  `Dynamics.continuous_measureReal_boxCylinder`,
  `Dynamics.continuous_setFamilyEntropy_boxPartition`,
  `Dynamics.upperSemicontinuous_zdMeasureEntropy`,
  `Dynamics.exists_isMaxOn_of_upperSemicontinuousOn`.
* `Dynamics.zdInvariantProb`, `Dynamics.zdInvariantProbOn`, `Dynamics.isClosed_zdInvariantProb`,
  `Dynamics.isCompact_zdInvariantProb`, `Dynamics.isClosed_zdInvariantProbOn`,
  `Dynamics.isCompact_zdInvariantProbOn`, `Dynamics.convex_toMeasure_image_zdInvariantProb`,
  `Dynamics.convex_toWeakDualBCF_image_zdInvariantProb`,
  `Dynamics.zdUniformProbMeasure`, `Dynamics.zdInvariantProb_nonempty`.
* `Dynamics.IsZdShiftErgodic`, `Dynamics.isZdShiftErgodic_iff_extreme_toWeakDualBCF`,
  `Dynamics.exists_isZdShiftErgodic_of_isCompact_face`,
  `Dynamics.subset_of_ergodic_subset_closed_convex`.
* `Dynamics.zdBoxAvgMeasure`, `Dynamics.integral_zdBoxAvgMeasure`,
  `Dynamics.mem_zdInvariantProb_of_mapClusterPt_zdBoxAvgMeasure`,
  `Dynamics.zdInvariantProbOn_nonempty`.
* `Dynamics.exists_zdMME_of_nonempty`, `Dynamics.zdTopEntropy_eq_sSup_zdMeasureEntropy`.

## References

* J. -R. Chazottes, T. Kucherenko, A. Quas, *Freezing Phase Transitions for Lattice Systems and
  Higher-Dimensional Subshifts*, arXiv:2504.20881 (2025) (source licensed under CC BY 4.0).
-/

public section

open Filter MeasureTheory Set SymbolicDynamics SymbolicDynamics.FullShift Topology
open scoped BoundedContinuousFunction ENNReal NNReal

namespace Dynamics

private lemma measure_finset_sum_apply {α ι : Type*} [MeasurableSpace α]
    (s : Finset ι) (m : ι → Measure α) (A : Set α) :
    (∑ i ∈ s, m i) A = ∑ i ∈ s, m i A := by
  classical
  induction s using Finset.induction with
  | empty => simp
  | insert a t ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha, FunLike.coe_add, Pi.add_apply, ih]

private lemma integrable_finset_sum_measure {α ι : Type*} [MeasurableSpace α]
    (s : Finset ι) (m : ι → Measure α) {f : α → ℝ}
    (hf : ∀ i ∈ s, Integrable f (m i)) :
    Integrable f (∑ i ∈ s, m i) := by
  classical
  induction s using Finset.induction with
  | empty => simp
  | insert a t ha ih =>
    rw [Finset.sum_insert ha]
    exact (hf a (Finset.mem_insert_self a t)).add_measure
      (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

private lemma integral_finset_sum_measure {α ι : Type*} [MeasurableSpace α]
    (s : Finset ι) (m : ι → Measure α) {f : α → ℝ}
    (hf : ∀ i ∈ s, Integrable f (m i)) :
    ∫ x, f x ∂(∑ i ∈ s, m i) = ∑ i ∈ s, ∫ x, f x ∂(m i) := by
  classical
  induction s using Finset.induction with
  | empty => simp
  | insert a t ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha]
    have hsum_int : Integrable f (∑ i ∈ t, m i) :=
      integrable_finset_sum_measure t m fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)
    rw [integral_add_measure (hf a (Finset.mem_insert_self a t)) hsum_int,
      ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)]

/-! ### 1. Topological Regularity, Cylinder Continuity, and USC of Entropy -/

section ContinuityAndUSC

variable {A : Type*} {d : ℕ}

/-- The $\mathbb{Z}^d$-shift `shift v` is continuous for the product topology on `A^(ℤ^d)`. -/
lemma continuous_zdShift [TopologicalSpace A] (v : Fin d → ℤ) :
    Continuous (shift (A := A) v) :=
  continuous_shift v

/-- The $\mathbb{Z}^d$-shift `shift v` is measurable on `A^(ℤ^d)`. -/
lemma measurable_zdShift [MeasurableSpace A] (v : Fin d → ℤ) :
    Measurable (shift (A := A) v) :=
  Measurable.of_eval fun k ↦ measurable_pi_apply (v + k)

/-- Every box cylinder `boxCylinder Λ w` is clopen when `A` has the discrete topology. -/
lemma isClopen_boxCylinder [TopologicalSpace A] [DiscreteTopology A]
    (Λ : Finset (Fin d → ℤ)) (w : Λ → A) :
    IsClopen (boxCylinder Λ w) := by
  rw [boxCylinder_eq_set_pi]
  constructor
  · exact isClosed_set_pi fun j _ ↦ isClosed_discrete _
  · exact isOpen_set_pi Λ.finite_toSet fun j _ ↦ isOpen_discrete _

/-- Every compact metrizable `A^(ℤ^d)` with finite discrete `A` satisfies `HasOuterApproxClosed`. -/
private lemma hasOuterApproxClosed_zdShift [Finite A] [TopologicalSpace A] [DiscreteTopology A] :
    HasOuterApproxClosed ((Fin d → ℤ) → A) := by
  have : TopologicalSpace.MetrizableSpace ((Fin d → ℤ) → A) :=
    TopologicalSpace.metrizableSpace_of_t3_secondCountable _
  infer_instance

/-- The indicator function of a box cylinder as a bounded continuous function. -/
private noncomputable def boxCylinderBCF [TopologicalSpace A] [DiscreteTopology A]
    (Λ : Finset (Fin d → ℤ)) (w : Λ → A) : ((Fin d → ℤ) → A) →ᵇ ℝ :=
  BoundedContinuousFunction.mkOfBound
    ⟨(boxCylinder Λ w).indicator (fun _ ↦ (1 : ℝ)),
      (isClopen_boxCylinder Λ w).continuous_indicator continuous_const⟩
    1 fun x y ↦ by
      rw [Real.dist_eq]
      by_cases hx : x ∈ boxCylinder Λ w <;> by_cases hy : y ∈ boxCylinder Λ w <;>
        simp [hx, hy]

/-- Weak-$*$ continuity of `μ ↦ μ.real (boxCylinder Λ w)`. -/
theorem continuous_measureReal_boxCylinder [TopologicalSpace A] [DiscreteTopology A]
    [MeasurableSpace A] [DiscreteMeasurableSpace A] [OpensMeasurableSpace ((Fin d → ℤ) → A)]
    (Λ : Finset (Fin d → ℤ)) (w : Λ → A) :
    Continuous (fun μ : ProbabilityMeasure ((Fin d → ℤ) → A) ↦
      (μ : Measure ((Fin d → ℤ) → A)).real (boxCylinder Λ w)) := by
  have hfn : (fun μ : ProbabilityMeasure ((Fin d → ℤ) → A) ↦
      (μ : Measure ((Fin d → ℤ) → A)).real (boxCylinder Λ w)) =
      fun μ : ProbabilityMeasure ((Fin d → ℤ) → A) ↦
        ∫ x, boxCylinderBCF Λ w x ∂(μ : Measure ((Fin d → ℤ) → A)) := by
    ext μ
    change (μ : Measure _).real (boxCylinder Λ w) =
      ∫ x, (boxCylinder Λ w).indicator (fun _ ↦ (1 : ℝ)) x ∂(μ : Measure _)
    rw [integral_indicator_const _ (measurableSet_boxCylinder Λ w), smul_eq_mul, mul_one]
  rw [hfn]
  exact ProbabilityMeasure.continuous_integral (boxCylinderBCF Λ w)

/-- Weak-$*$ continuity of finite-box partition entropy `μ ↦ H_μ(boxPartition A d Λ)`. -/
theorem continuous_setFamilyEntropy_boxPartition [Fintype A] [Nonempty A]
    [TopologicalSpace A] [DiscreteTopology A]
    [MeasurableSpace A] [DiscreteMeasurableSpace A] [OpensMeasurableSpace ((Fin d → ℤ) → A)]
    (Λ : Finset (Fin d → ℤ)) :
    Continuous (fun μ : ProbabilityMeasure ((Fin d → ℤ) → A) ↦
      setFamilyEntropy (μ : Measure ((Fin d → ℤ) → A)) (boxPartition A d Λ)) := by
  classical
  have hfn : (fun μ : ProbabilityMeasure ((Fin d → ℤ) → A) ↦
      setFamilyEntropy (μ : Measure ((Fin d → ℤ) → A)) (boxPartition A d Λ)) =
      fun μ : ProbabilityMeasure ((Fin d → ℤ) → A) ↦ ∑ w : Λ → A,
        Real.negMulLog ((μ : Measure ((Fin d → ℤ) → A)).real (boxCylinder Λ w)) := by
    ext μ
    exact setFamilyEntropy_boxPartition (μ : Measure ((Fin d → ℤ) → A)) Λ
  rw [hfn]
  have hsum : ∀ s : Finset (Λ → A),
      Continuous (fun μ : ProbabilityMeasure ((Fin d → ℤ) → A) ↦
        ∑ w ∈ s, Real.negMulLog ((μ : Measure ((Fin d → ℤ) → A)).real (boxCylinder Λ w))) := by
    intro s
    induction s using Finset.induction with
    | empty => simpa using continuous_const
    | insert a t ha ih =>
      simp_rw [Finset.sum_insert ha]
      exact (Real.continuous_negMulLog.comp (continuous_measureReal_boxCylinder Λ a)).add ih
  exact hsum Finset.univ

/-- **Upper semi-continuity of measure-theoretic entropy**: `μ ↦ zdMeasureEntropy μ` is
upper semi-continuous on `ProbabilityMeasure ((Fin d → ℤ) → A)` in the weak-$*$ topology. -/
theorem upperSemicontinuous_zdMeasureEntropy [Fintype A] [Nonempty A]
    [TopologicalSpace A] [DiscreteTopology A]
    [MeasurableSpace A] [DiscreteMeasurableSpace A] [OpensMeasurableSpace ((Fin d → ℤ) → A)] :
    UpperSemicontinuous (fun μ : ProbabilityMeasure ((Fin d → ℤ) → A) ↦
      zdMeasureEntropy (μ : Measure ((Fin d → ℤ) → A))) := by
  let f : {n : ℕ // 1 ≤ n} → ProbabilityMeasure ((Fin d → ℤ) → A) → ℝ :=
    fun n μ ↦
      setFamilyEntropy (μ : Measure _) (boxPartition A d (ergBox d n.val)) / (n.val ^ d : ℝ)
  have heq : (fun μ : ProbabilityMeasure ((Fin d → ℤ) → A) ↦
      zdMeasureEntropy (μ : Measure ((Fin d → ℤ) → A))) =
      fun μ : ProbabilityMeasure ((Fin d → ℤ) → A) ↦ ⨅ n : {n : ℕ // 1 ≤ n}, f n μ := by
    ext μ
    rw [zdMeasureEntropy_def, iInf]
    congr 1
    ext r
    simp only [Set.mem_image, Set.mem_Ici, Set.mem_range, Subtype.exists, exists_prop, f]
  rw [heq]
  refine upperSemicontinuous_ciInf (fun μ ↦ ⟨0, ?_⟩) fun n ↦ ?_
  · rintro _ ⟨k, rfl⟩
    exact div_nonneg (setFamilyEntropy_nonneg _ _) (pow_nonneg (Nat.cast_nonneg _) _)
  · exact
      ((continuous_setFamilyEntropy_boxPartition (ergBox d n.val)).div_const _).upperSemicontinuous

/-- An upper semi-continuous real-valued function on a nonempty compact set attains its maximum. -/
theorem exists_isMaxOn_of_upperSemicontinuousOn {X : Type*} [TopologicalSpace X]
    {K : Set X} (hK : IsCompact K) (hne : K.Nonempty)
    {f : X → ℝ} (hf : UpperSemicontinuousOn f K) :
    ∃ x ∈ K, IsMaxOn f K x :=
  hf.exists_isMaxOn hne hK

end ContinuityAndUSC

/-! ### 2. Shift-Invariant Probability Measures: Compactness and Convexity -/

section InvariantProb

variable {A : Type*} {d : ℕ}

/-- The set of $\mathbb{Z}^d$-shift-invariant Borel probability measures on `A^(ℤ^d)`. -/
def zdInvariantProb (A : Type*) [MeasurableSpace A] (d : ℕ) :
    Set (ProbabilityMeasure ((Fin d → ℤ) → A)) :=
  {μ : ProbabilityMeasure ((Fin d → ℤ) → A) | IsZdShiftInvariant (μ : Measure ((Fin d → ℤ) → A))}

/-- Definitional unfolding of `zdInvariantProb`. -/
lemma zdInvariantProb_def (A : Type*) [MeasurableSpace A] (d : ℕ) :
    zdInvariantProb A d =
      {μ : ProbabilityMeasure ((Fin d → ℤ) → A) |
        IsZdShiftInvariant (μ : Measure ((Fin d → ℤ) → A))} := by rfl

/-- Membership characterization of `zdInvariantProb`. -/
@[simp, grind =]
lemma mem_zdInvariantProb_iff [MeasurableSpace A] {μ : ProbabilityMeasure ((Fin d → ℤ) → A)} :
    μ ∈ zdInvariantProb A d ↔ IsZdShiftInvariant (μ : Measure ((Fin d → ℤ) → A)) := Iff.rfl

/-- Shift-invariance in `ProbabilityMeasure` expressed via `ProbabilityMeasure.map`. -/
lemma mem_zdInvariantProb_iff_map_eq [MeasurableSpace A]
    {μ : ProbabilityMeasure ((Fin d → ℤ) → A)} :
    μ ∈ zdInvariantProb A d ↔ ∀ v : Fin d → ℤ, μ.map (shift v) = μ := by
  rw [mem_zdInvariantProb_iff, isZdShiftInvariant_iff]
  exact ⟨fun h v ↦ ProbabilityMeasure.toMeasure_injective (by
    simpa only [ProbabilityMeasure.toMeasure_map] using (h v).map_eq),
   fun h v ↦ ⟨measurable_zdShift v, congrArg ProbabilityMeasure.toMeasure (h v)⟩⟩

/-- The set of $\mathbb{Z}^d$-shift-invariant probability measures supported on a subshift `X₀`. -/
def zdInvariantProbOn [TopologicalSpace A] [MeasurableSpace A] (X₀ : Subshift A (Fin d → ℤ)) :
    Set (ProbabilityMeasure ((Fin d → ℤ) → A)) :=
  {μ ∈ zdInvariantProb A d | (μ : Measure ((Fin d → ℤ) → A)) X₀.carrierᶜ = 0}

/-- Definitional unfolding of `zdInvariantProbOn`. -/
lemma zdInvariantProbOn_def [TopologicalSpace A] [MeasurableSpace A]
    (X₀ : Subshift A (Fin d → ℤ)) :
    zdInvariantProbOn X₀ =
      {μ ∈ zdInvariantProb A d | (μ : Measure ((Fin d → ℤ) → A)) X₀.carrierᶜ = 0} := by rfl

/-- Membership characterization of `zdInvariantProbOn`. -/
@[simp, grind =]
lemma mem_zdInvariantProbOn_iff [TopologicalSpace A] [MeasurableSpace A]
    {X₀ : Subshift A (Fin d → ℤ)} {μ : ProbabilityMeasure ((Fin d → ℤ) → A)} :
    μ ∈ zdInvariantProbOn X₀ ↔
      μ ∈ zdInvariantProb A d ∧ (μ : Measure ((Fin d → ℤ) → A)) X₀.carrierᶜ = 0 := Iff.rfl

/-- On the full shift, `zdInvariantProbOn` coincides with `zdInvariantProb`. -/
@[simp]
lemma zdInvariantProbOn_fullShift [TopologicalSpace A] [MeasurableSpace A] :
    zdInvariantProbOn (fullShift A (Fin d → ℤ)) = zdInvariantProb A d := by
  ext μ
  simp [fullShift]

/-- Monotonicity of `zdInvariantProbOn` with respect to subshift inclusion. -/
lemma zdInvariantProbOn_mono [TopologicalSpace A] [MeasurableSpace A]
    {X₀ X₁ : Subshift A (Fin d → ℤ)} (hsub : X₀.carrier ⊆ X₁.carrier) :
    zdInvariantProbOn X₀ ⊆ zdInvariantProbOn X₁ :=
  fun _ ⟨hinv, h0⟩ ↦ ⟨hinv, measure_mono_null (Set.compl_subset_compl.mpr hsub) h0⟩

/-- The uniform Bernoulli product measure bundled as a `ProbabilityMeasure`. -/
noncomputable def zdUniformProbMeasure (A : Type*) [Fintype A] [Nonempty A]
    [MeasurableSpace A] (d : ℕ) : ProbabilityMeasure ((Fin d → ℤ) → A) :=
  ⟨zdUniformMeasure A d, inferInstance⟩

/-- Underlying measure of `zdUniformProbMeasure`. -/
@[simp]
lemma coe_zdUniformProbMeasure (A : Type*) [Fintype A] [Nonempty A]
    [MeasurableSpace A] (d : ℕ) :
    (zdUniformProbMeasure A d : Measure ((Fin d → ℤ) → A)) = zdUniformMeasure A d := by rfl

/-- `zdUniformProbMeasure A d` belongs to `zdInvariantProb A d`. -/
lemma zdUniformProbMeasure_mem_zdInvariantProb (A : Type*) [Fintype A] [Nonempty A]
    [MeasurableSpace A] (d : ℕ) :
    zdUniformProbMeasure A d ∈ zdInvariantProb A d :=
  isZdShiftInvariant_zdUniformMeasure A d

/-- `zdInvariantProb A d` is nonempty for any nonempty finite alphabet `A`. -/
lemma zdInvariantProb_nonempty (A : Type*) [Finite A] [Nonempty A]
    [MeasurableSpace A] (d : ℕ) :
    (zdInvariantProb A d).Nonempty := by
  have : Fintype A := Fintype.ofFinite A
  exact ⟨zdUniformProbMeasure A d, zdUniformProbMeasure_mem_zdInvariantProb A d⟩

/-- Weak-$*$ closedness of `zdInvariantProb A d`. -/
theorem isClosed_zdInvariantProb [Finite A] [TopologicalSpace A] [DiscreteTopology A]
    [MeasurableSpace A] [BorelSpace A] :
    IsClosed (zdInvariantProb A d) := by
  have : HasOuterApproxClosed ((Fin d → ℤ) → A) := hasOuterApproxClosed_zdShift
  rw [show zdInvariantProb A d =
      ⋂ v : Fin d → ℤ, {μ : ProbabilityMeasure ((Fin d → ℤ) → A) | μ.map (shift v) = μ} by
    ext μ
    simp only [Set.mem_iInter, Set.mem_ofPred_eq]
    exact mem_zdInvariantProb_iff_map_eq]
  exact isClosed_iInter fun v ↦
    isClosed_eq (ProbabilityMeasure.continuous_map (continuous_zdShift v)) continuous_id

/-- Weak-$*$ compactness of `zdInvariantProb A d`. -/
theorem isCompact_zdInvariantProb [Finite A] [TopologicalSpace A] [DiscreteTopology A]
    [MeasurableSpace A] [BorelSpace A] :
    IsCompact (zdInvariantProb A d) :=
  isClosed_zdInvariantProb.isCompact

/-- Weak-$*$ closedness of `{μ | μ Kᶜ = 0}` for closed `K ⊆ A^(ℤ^d)` (Portmanteau). -/
lemma isClosed_probMeasure_compl_eq_zero_zd [Finite A] [TopologicalSpace A] [DiscreteTopology A]
    [MeasurableSpace A] [BorelSpace A] {K : Set ((Fin d → ℤ) → A)} (hK : IsClosed K) :
    IsClosed {μ : ProbabilityMeasure ((Fin d → ℤ) → A) | (μ : Measure _) Kᶜ = 0} := by
  have : HasOuterApproxClosed ((Fin d → ℤ) → A) := hasOuterApproxClosed_zdShift
  rw [← closure_subset_iff_isClosed]
  intro μ hμ
  set S : Set (ProbabilityMeasure ((Fin d → ℤ) → A)) := {ν | (ν : Measure _) Kᶜ = 0}
  have _ : (𝓝[S] μ).NeBot := mem_closure_iff_nhdsWithin_neBot.mp hμ
  have hls := ProbabilityMeasure.limsup_measure_closed_le_of_tendsto
    (continuous_id.continuousWithinAt :
      Tendsto (fun ν : ProbabilityMeasure ((Fin d → ℤ) → A) ↦ ν) (𝓝[S] μ) (𝓝 μ))
    hK
  dsimp only [id_eq] at hls
  rw [limsup_congr (eventually_nhdsWithin_of_forall fun ν hν ↦
      (prob_compl_eq_zero_iff₀ hK.measurableSet.nullMeasurableSet).mp hν), limsup_const] at hls
  exact (prob_compl_eq_zero_iff₀ hK.measurableSet.nullMeasurableSet).mpr
    (le_antisymm prob_le_one hls)

/-- Weak-$*$ closedness of `zdInvariantProbOn X₀`. -/
theorem isClosed_zdInvariantProbOn [Finite A] [TopologicalSpace A] [DiscreteTopology A]
    [MeasurableSpace A] [BorelSpace A] (X₀ : Subshift A (Fin d → ℤ)) :
    IsClosed (zdInvariantProbOn X₀) :=
  isClosed_zdInvariantProb.inter (isClosed_probMeasure_compl_eq_zero_zd X₀.isClosed)

/-- Weak-$*$ compactness of `zdInvariantProbOn X₀`. -/
theorem isCompact_zdInvariantProbOn [Finite A] [TopologicalSpace A] [DiscreteTopology A]
    [MeasurableSpace A] [BorelSpace A] (X₀ : Subshift A (Fin d → ℤ)) :
    IsCompact (zdInvariantProbOn X₀) :=
  (isClosed_zdInvariantProbOn X₀).isCompact

/-- `ℝ≥0`-convexity of the underlying `Measure` image of `zdInvariantProbOn X₀`. -/
theorem convex_toMeasure_image_zdInvariantProbOn [TopologicalSpace A] [MeasurableSpace A]
    (X₀ : Subshift A (Fin d → ℤ)) :
    Convex ℝ≥0
      (((↑) : ProbabilityMeasure ((Fin d → ℤ) → A) → Measure ((Fin d → ℤ) → A)) ''
        zdInvariantProbOn X₀) := by
  rintro _ ⟨μ₁, ⟨hμ₁, hK₁⟩, rfl⟩ _ ⟨μ₂, ⟨hμ₂, hK₂⟩, rfl⟩ a b _ _ hab
  rw [mem_zdInvariantProb_iff, isZdShiftInvariant_iff] at hμ₁ hμ₂
  let ν : ProbabilityMeasure ((Fin d → ℤ) → A) :=
    ⟨a • (μ₁ : Measure _) + b • (μ₂ : Measure _), ⟨by
      simp only [FunLike.coe_add, Measure.coe_nnreal_smul_apply, Pi.add_apply, measure_univ,
        mul_one, ← ENNReal.coe_add, hab, ENNReal.coe_one]⟩⟩
  refine ⟨ν, ⟨?_, ?_⟩, rfl⟩
  · rw [mem_zdInvariantProb_iff, isZdShiftInvariant_iff]
    intro v
    refine ⟨measurable_zdShift v, ?_⟩
    ext s hs
    rw [Measure.map_apply (measurable_zdShift v) hs]
    simp only [ν, ProbabilityMeasure.coe_mk, FunLike.coe_add, Measure.coe_nnreal_smul_apply,
      Pi.add_apply, (hμ₁ v).measure_preimage hs.nullMeasurableSet,
      (hμ₂ v).measure_preimage hs.nullMeasurableSet]
  · simp [ν, hK₁, hK₂]

/-- `ℝ≥0`-convexity of the underlying `Measure` image of `zdInvariantProb A d`. -/
theorem convex_toMeasure_image_zdInvariantProb [TopologicalSpace A] [MeasurableSpace A] :
    Convex ℝ≥0
      (((↑) : ProbabilityMeasure ((Fin d → ℤ) → A) → Measure ((Fin d → ℤ) → A)) ''
        zdInvariantProb A d) := by
  simpa only [zdInvariantProbOn_fullShift] using
    convex_toMeasure_image_zdInvariantProbOn (fullShift A (Fin d → ℤ))

/-- Weak-$*$ `ℝ`-convexity of `zdInvariantProbOn X₀` under `toWeakDualBCF`. -/
theorem convex_toWeakDualBCF_image_zdInvariantProbOn [Finite A] [TopologicalSpace A]
    [DiscreteTopology A] [MeasurableSpace A] [BorelSpace A] (X₀ : Subshift A (Fin d → ℤ)) :
    Convex ℝ (ProbabilityMeasure.toWeakDualBCF '' zdInvariantProbOn X₀) :=
  convex_image_toWeakDualBCF_of_convex_toMeasure (convex_toMeasure_image_zdInvariantProbOn X₀)

/-- Weak-$*$ `ℝ`-convexity of `zdInvariantProb A d` under `toWeakDualBCF`. -/
theorem convex_toWeakDualBCF_image_zdInvariantProb [Finite A] [TopologicalSpace A]
    [DiscreteTopology A] [MeasurableSpace A] [BorelSpace A] :
    Convex ℝ (ProbabilityMeasure.toWeakDualBCF '' zdInvariantProb A d) :=
  convex_image_toWeakDualBCF_of_convex_toMeasure convex_toMeasure_image_zdInvariantProb

end InvariantProb

/-! ### 3. Ergodic Measures and Krein–Milman on Compact Faces -/

section ErgodicKreinMilman

variable {A : Type*} {d : ℕ}

/-- A measure `μ` on `A^(ℤ^d)` is **$\mathbb{Z}^d$-shift-ergodic** if the family of all shifts
`v ↦ shift v` is ergodic (`MeasureTheory.IsFamilyErgodic`). -/
def IsZdShiftErgodic [MeasurableSpace A] (μ : Measure ((Fin d → ℤ) → A)) : Prop :=
  IsFamilyErgodic (shift (A := A) (G := Fin d → ℤ)) μ

/-- Definitional unfolding of `IsZdShiftErgodic`. -/
lemma isZdShiftErgodic_def [MeasurableSpace A] (μ : Measure ((Fin d → ℤ) → A)) :
    IsZdShiftErgodic μ = IsFamilyErgodic (shift (A := A) (G := Fin d → ℤ)) μ := by rfl

/-- Membership / iff unfolding of `IsZdShiftErgodic`. -/
@[simp, grind =]
lemma isZdShiftErgodic_iff [MeasurableSpace A] {μ : Measure ((Fin d → ℤ) → A)} :
    IsZdShiftErgodic μ ↔ IsFamilyErgodic (shift (A := A) (G := Fin d → ℤ)) μ := Iff.rfl

/-- Every $\mathbb{Z}^d$-shift-ergodic measure is $\mathbb{Z}^d$-shift-invariant. -/
lemma IsZdShiftErgodic.isZdShiftInvariant [MeasurableSpace A] {μ : Measure ((Fin d → ℤ) → A)}
    (h : IsZdShiftErgodic μ) : IsZdShiftInvariant μ :=
  isZdShiftInvariant_iff.mpr h.isFamilyMeasurePreserving

/-- For a $\mathbb{Z}^d$-shift-ergodic probability measure `μ` and any subshift `X₀`, either
`μ X₀.carrier = 0` or `μ X₀.carrierᶜ = 0`. -/
lemma IsZdShiftErgodic.measure_subshift_zero_or_compl_zero [TopologicalSpace A]
    [MeasurableSpace A] [OpensMeasurableSpace ((Fin d → ℤ) → A)]
    {μ : Measure ((Fin d → ℤ) → A)} (h : IsZdShiftErgodic μ) (X₀ : Subshift A (Fin d → ℤ)) :
    μ X₀.carrier = 0 ∨ μ X₀.carrierᶜ = 0 := by
  refine h.2 X₀.carrier X₀.isClosed.measurableSet fun v ↦ ?_
  have hpre : shift v ⁻¹' X₀.carrier = X₀.carrier := by
    ext x
    simp only [Set.mem_preimage]
    refine ⟨fun hx ↦ ?_, fun hx ↦ X₀.mapsTo v hx⟩
    have h1 := X₀.mapsTo (-v) hx
    have h2 : shift (-v) (shift v x) = x := by
      ext u; simp [shift_apply, ← add_assoc]
    rwa [h2] at h1
  rw [hpre]

/-- Helper bridging an `openSegment ℝ` relation in `WeakDual` to an `ℝ≥0` measure convex
combination. -/
private lemma toMeasure_eq_of_openSegment_toWeakDualBCF [Finite A] [TopologicalSpace A]
    [DiscreteTopology A] [MeasurableSpace A] [BorelSpace A]
    {μ ν₁ ν₂ : ProbabilityMeasure ((Fin d → ℤ) → A)}
    (hseg : μ.toWeakDualBCF ∈ openSegment ℝ ν₁.toWeakDualBCF ν₂.toWeakDualBCF) :
    ∃ a b : ℝ≥0, 0 < a ∧ 0 < b ∧ a + b = 1 ∧
      (μ : Measure ((Fin d → ℤ) → A)) =
        a • (ν₁ : Measure ((Fin d → ℤ) → A)) + b • (ν₂ : Measure ((Fin d → ℤ) → A)) := by
  have : HasOuterApproxClosed ((Fin d → ℤ) → A) := hasOuterApproxClosed_zdShift
  obtain ⟨a, b, ha, hb, hab, hcomb⟩ := hseg
  let a' : ℝ≥0 := ⟨a, ha.le⟩
  let b' : ℝ≥0 := ⟨b, hb.le⟩
  have hab' : a' + b' = 1 := NNReal.eq hab
  have hprob : IsProbabilityMeasure
      (a' • (ν₁ : Measure ((Fin d → ℤ) → A)) + b' • (ν₂ : Measure ((Fin d → ℤ) → A))) := ⟨by
    simp only [FunLike.coe_add, Measure.coe_nnreal_smul_apply, Pi.add_apply, measure_univ,
      mul_one, ← ENNReal.coe_add, hab', ENNReal.coe_one]⟩
  let νMix : ProbabilityMeasure ((Fin d → ℤ) → A) :=
    ⟨a' • (ν₁ : Measure ((Fin d → ℤ) → A)) + b' • (ν₂ : Measure ((Fin d → ℤ) → A)), hprob⟩
  have hdual : νMix.toWeakDualBCF = μ.toWeakDualBCF := by
    rw [← hcomb]
    refine WeakDual.toStrongDual.injective ?_
    ext f
    simp only [map_add, map_smul, add_apply, smul_apply,
      WeakDual.toStrongDual_apply, ProbabilityMeasure.toWeakDualBCF_apply, smul_eq_mul]
    change ∫ x, f x ∂(a' • (ν₁ : Measure ((Fin d → ℤ) → A)) +
      b' • (ν₂ : Measure ((Fin d → ℤ) → A))) = _
    have hint₁ : Integrable f (a' • (ν₁ : Measure ((Fin d → ℤ) → A))) :=
      (BoundedContinuousFunction.integrable (ν₁ : Measure ((Fin d → ℤ) → A)) f).smul_measure
        ENNReal.coe_ne_top
    have hint₂ : Integrable f (b' • (ν₂ : Measure ((Fin d → ℤ) → A))) :=
      (BoundedContinuousFunction.integrable (ν₂ : Measure ((Fin d → ℤ) → A)) f).smul_measure
        ENNReal.coe_ne_top
    rw [integral_add_measure hint₁ hint₂, integral_smul_nnreal_measure,
      integral_smul_nnreal_measure]
    simp only [NNReal.smul_def, smul_eq_mul]
    rfl
  exact ⟨a', b', by exact_mod_cast ha, by exact_mod_cast hb, hab',
    congrArg ProbabilityMeasure.toMeasure (injective_toWeakDualBCF hdual).symm⟩

/-- **Extreme-point characterization of ergodicity in the weak-$*$ dual**: a shift-invariant
probability measure `μ` is ergodic iff `μ.toWeakDualBCF` is an extreme point of
`ProbabilityMeasure.toWeakDualBCF '' zdInvariantProb A d`. -/
theorem isZdShiftErgodic_iff_extreme_toWeakDualBCF [Finite A] [TopologicalSpace A]
    [DiscreteTopology A] [MeasurableSpace A] [BorelSpace A]
    {μ : ProbabilityMeasure ((Fin d → ℤ) → A)} (hμ : μ ∈ zdInvariantProb A d) :
    IsZdShiftErgodic (μ : Measure ((Fin d → ℤ) → A)) ↔
      μ.toWeakDualBCF ∈
        (ProbabilityMeasure.toWeakDualBCF '' zdInvariantProb A d).extremePoints ℝ := by
  have : HasOuterApproxClosed ((Fin d → ℤ) → A) := hasOuterApproxClosed_zdShift
  have hμ_mp : IsFamilyMeasurePreserving (shift (A := A)) (μ : Measure ((Fin d → ℤ) → A)) :=
    isZdShiftInvariant_iff.mp (mem_zdInvariantProb_iff.mp hμ)
  rw [isZdShiftErgodic_iff, isFamilyErgodic_iff_extreme_convex hμ_mp, mem_extremePoints_iff_left]
  constructor
  · intro herg
    refine ⟨⟨μ, hμ, rfl⟩, ?_⟩
    rintro _ ⟨ν₁, hν₁, rfl⟩ _ ⟨ν₂, hν₂, rfl⟩ hseg
    obtain ⟨a', b', ha', hb', hab', hmeas_eq⟩ := toMeasure_eq_of_openSegment_toWeakDualBCF hseg
    have hb_eq : (b' : ℝ≥0∞) = 1 - (a' : ℝ≥0∞) := by
      rw [← ENNReal.coe_one, ← hab', ENNReal.coe_add,
        ENNReal.add_sub_cancel_left ENNReal.coe_ne_top]
    have hconv : (μ : Measure ((Fin d → ℤ) → A)) =
        (a' : ℝ≥0∞) • (ν₁ : Measure ((Fin d → ℤ) → A)) +
        (1 - (a' : ℝ≥0∞)) • (ν₂ : Measure ((Fin d → ℤ) → A)) := by
      ext s _
      simpa [hb_eq, Measure.coe_nnreal_smul_apply] using
        congrArg (fun m : Measure ((Fin d → ℤ) → A) ↦ m s) hmeas_eq
    have ha_lt1 : (a' : ℝ≥0∞) < 1 := by
      rw [← ENNReal.coe_one, ENNReal.coe_lt_coe]
      exact lt_of_lt_of_le (lt_add_of_pos_right a' hb') (by rw [hab'])
    have ha_pos : (0 : ℝ≥0∞) < (a' : ℝ≥0∞) := ENNReal.coe_pos.mpr ha'
    have hν₁_eq : (ν₁ : Measure ((Fin d → ℤ) → A)) = (μ : Measure ((Fin d → ℤ) → A)) :=
      herg (ν₁ : Measure ((Fin d → ℤ) → A)) (ν₂ : Measure ((Fin d → ℤ) → A)) (a' : ℝ≥0∞)
        inferInstance inferInstance
        (isZdShiftInvariant_iff.mp (mem_zdInvariantProb_iff.mp hν₁))
        (isZdShiftInvariant_iff.mp (mem_zdInvariantProb_iff.mp hν₂)) ⟨ha_pos, ha_lt1⟩ hconv
    exact congrArg ProbabilityMeasure.toWeakDualBCF (ProbabilityMeasure.toMeasure_injective hν₁_eq)
  · intro hext ν₁ ν₂ t hprob₁ hprob₂ hν₁ hν₂ ht hconv
    let p₁ : ProbabilityMeasure ((Fin d → ℤ) → A) := ⟨ν₁, hprob₁⟩
    let p₂ : ProbabilityMeasure ((Fin d → ℤ) → A) := ⟨ν₂, hprob₂⟩
    have ht_top : t ≠ ⊤ := ne_top_of_lt ht.2
    let a : ℝ := t.toReal
    let b : ℝ := (1 - t).toReal
    have ha : 0 < a := ENNReal.toReal_pos ht.1.ne' ht_top
    have hb : 0 < b := ENNReal.toReal_pos (tsub_pos_of_lt ht.2).ne'
      (ne_top_of_le_ne_top ENNReal.one_ne_top tsub_le_self)
    have hab : a + b = 1 := by
      rw [← ENNReal.toReal_add ht_top (ne_top_of_le_ne_top ENNReal.one_ne_top tsub_le_self),
        add_tsub_cancel_of_le ht.2.le, ENNReal.toReal_one]
    have hcomb : a • p₁.toWeakDualBCF + b • p₂.toWeakDualBCF = μ.toWeakDualBCF := by
      refine WeakDual.toStrongDual.injective ?_
      ext f
      simp only [map_add, map_smul, add_apply, smul_apply,
        WeakDual.toStrongDual_apply, ProbabilityMeasure.toWeakDualBCF_apply, smul_eq_mul]
      rw [hconv]
      have hint₁ : Integrable f (t • ν₁) :=
        (BoundedContinuousFunction.integrable ν₁ f).smul_measure ht_top
      have hint₂ : Integrable f ((1 - t) • ν₂) :=
        (BoundedContinuousFunction.integrable ν₂ f).smul_measure
          (ne_top_of_le_ne_top ENNReal.one_ne_top tsub_le_self)
      rw [integral_add_measure hint₁ hint₂, integral_smul_measure, integral_smul_measure]
      rfl
    have hmem_seg : μ.toWeakDualBCF ∈ openSegment ℝ p₁.toWeakDualBCF p₂.toWeakDualBCF :=
      ⟨a, b, ha, hb, hab, hcomb⟩
    have hdual_eq : p₁.toWeakDualBCF = μ.toWeakDualBCF :=
      hext.2 p₁.toWeakDualBCF
        ⟨p₁, mem_zdInvariantProb_iff.mpr (isZdShiftInvariant_iff.mpr hν₁), rfl⟩
        p₂.toWeakDualBCF
        ⟨p₂, mem_zdInvariantProb_iff.mpr (isZdShiftInvariant_iff.mpr hν₂), rfl⟩ hmem_seg
    exact congrArg ProbabilityMeasure.toMeasure (injective_toWeakDualBCF hdual_eq)

/-- Helper: every extreme point of a face `F ⊆ zdInvariantProb A d` is ergodic. -/
private lemma isZdShiftErgodic_of_mem_extremePoints_face [Finite A] [TopologicalSpace A]
    [DiscreteTopology A] [MeasurableSpace A] [BorelSpace A]
    {F : Set (ProbabilityMeasure ((Fin d → ℤ) → A))}
    (hF_sub : F ⊆ zdInvariantProb A d)
    (hF_face : ∀ {μ μ₁ μ₂ : ProbabilityMeasure ((Fin d → ℤ) → A)} {a b : ℝ≥0},
      μ ∈ F → μ₁ ∈ zdInvariantProb A d → μ₂ ∈ zdInvariantProb A d →
      0 < a → 0 < b → a + b = 1 →
      (μ : Measure ((Fin d → ℤ) → A)) =
        a • (μ₁ : Measure ((Fin d → ℤ) → A)) + b • (μ₂ : Measure ((Fin d → ℤ) → A)) → μ₁ ∈ F)
    {μ : ProbabilityMeasure ((Fin d → ℤ) → A)} (hμF : μ ∈ F)
    (hw : μ.toWeakDualBCF ∈ (ProbabilityMeasure.toWeakDualBCF '' F).extremePoints ℝ) :
    IsZdShiftErgodic (μ : Measure ((Fin d → ℤ) → A)) := by
  rw [isZdShiftErgodic_iff_extreme_toWeakDualBCF (hF_sub hμF), mem_extremePoints_iff_left]
  refine ⟨⟨μ, hF_sub hμF, rfl⟩, ?_⟩
  rintro _ ⟨ν₁, hν₁, rfl⟩ _ ⟨ν₂, hν₂, rfl⟩ hseg
  obtain ⟨a', b', ha', hb', hab', hmeas_eq⟩ := toMeasure_eq_of_openSegment_toWeakDualBCF hseg
  have hν₁F : ν₁ ∈ F := hF_face hμF hν₁ hν₂ ha' hb' hab' hmeas_eq
  have hν₂F : ν₂ ∈ F := hF_face hμF hν₂ hν₁ hb' ha' (by rw [add_comm]; exact hab')
    (by rw [add_comm]; exact hmeas_eq)
  exact (mem_extremePoints_iff_left.mp hw).2 ν₁.toWeakDualBCF ⟨ν₁, hν₁F, rfl⟩
    ν₂.toWeakDualBCF ⟨ν₂, hν₂F, rfl⟩ hseg

/-- **Krein–Milman ergodic existence on compact faces**: if `F ⊆ zdInvariantProb A d` is nonempty,
weak-$*$ compact, and a face (closed under convex components within `zdInvariantProb A d`), then
`F` contains a $\mathbb{Z}^d$-shift-ergodic probability measure. -/
theorem exists_isZdShiftErgodic_of_isCompact_face [Finite A] [TopologicalSpace A]
    [DiscreteTopology A] [MeasurableSpace A] [BorelSpace A]
    {F : Set (ProbabilityMeasure ((Fin d → ℤ) → A))}
    (hF_sub : F ⊆ zdInvariantProb A d) (hF_ne : F.Nonempty) (hF_comp : IsCompact F)
    (hF_face : ∀ {μ μ₁ μ₂ : ProbabilityMeasure ((Fin d → ℤ) → A)} {a b : ℝ≥0},
      μ ∈ F → μ₁ ∈ zdInvariantProb A d → μ₂ ∈ zdInvariantProb A d →
      0 < a → 0 < b → a + b = 1 →
      (μ : Measure ((Fin d → ℤ) → A)) =
        a • (μ₁ : Measure ((Fin d → ℤ) → A)) + b • (μ₂ : Measure ((Fin d → ℤ) → A)) → μ₁ ∈ F) :
    ∃ μ ∈ F, IsZdShiftErgodic (μ : Measure ((Fin d → ℤ) → A)) := by
  have : LocallyConvexSpace ℝ (WeakDual ℝ (((Fin d → ℤ) → A) →ᵇ ℝ)) :=
    weakDual_locallyConvexSpace _
  have hImg_comp : IsCompact (ProbabilityMeasure.toWeakDualBCF '' F) :=
    hF_comp.image continuous_toWeakDualBCF
  obtain ⟨w, hw⟩ := hImg_comp.extremePoints_nonempty (hF_ne.image _)
  obtain ⟨μ, hμF, rfl⟩ := hw.1
  exact ⟨μ, hμF, isZdShiftErgodic_of_mem_extremePoints_face hF_sub hF_face hμF hw⟩

/-- **Krein–Milman reduction to ergodic points**: if `F ⊆ zdInvariantProb A d` is compact,
`ℝ≥0`-convex, and a face, `K ⊆ zdInvariantProb A d` is closed and `ℝ≥0`-convex, and every
ergodic measure in `F` belongs to `K`, then `F ⊆ K`. -/
theorem subset_of_ergodic_subset_closed_convex [Finite A] [TopologicalSpace A]
    [DiscreteTopology A] [MeasurableSpace A] [BorelSpace A]
    {F K : Set (ProbabilityMeasure ((Fin d → ℤ) → A))}
    (hF_sub : F ⊆ zdInvariantProb A d) (hF_comp : IsCompact F)
    (hF_conv : Convex ℝ≥0
      (((↑) : ProbabilityMeasure ((Fin d → ℤ) → A) → Measure ((Fin d → ℤ) → A)) '' F))
    (hF_face : ∀ {μ μ₁ μ₂ : ProbabilityMeasure ((Fin d → ℤ) → A)} {a b : ℝ≥0},
      μ ∈ F → μ₁ ∈ zdInvariantProb A d → μ₂ ∈ zdInvariantProb A d →
      0 < a → 0 < b → a + b = 1 →
      (μ : Measure ((Fin d → ℤ) → A)) =
        a • (μ₁ : Measure ((Fin d → ℤ) → A)) + b • (μ₂ : Measure ((Fin d → ℤ) → A)) → μ₁ ∈ F)
    (hK_closed : IsClosed K)
    (hK_conv : Convex ℝ≥0
      (((↑) : ProbabilityMeasure ((Fin d → ℤ) → A) → Measure ((Fin d → ℤ) → A)) '' K))
    (herg : ∀ μ ∈ F, IsZdShiftErgodic (μ : Measure ((Fin d → ℤ) → A)) → μ ∈ K) :
    F ⊆ K := by
  have : HasOuterApproxClosed ((Fin d → ℤ) → A) := hasOuterApproxClosed_zdShift
  have : LocallyConvexSpace ℝ (WeakDual ℝ (((Fin d → ℤ) → A) →ᵇ ℝ)) :=
    weakDual_locallyConvexSpace _
  have hF_img_comp : IsCompact (ProbabilityMeasure.toWeakDualBCF '' F) :=
    hF_comp.image continuous_toWeakDualBCF
  have hF_img_conv : Convex ℝ (ProbabilityMeasure.toWeakDualBCF '' F) :=
    convex_image_toWeakDualBCF_of_convex_toMeasure hF_conv
  have hK_img_closed : IsClosed (ProbabilityMeasure.toWeakDualBCF '' K) :=
    (hK_closed.isCompact.image continuous_toWeakDualBCF).isClosed
  have hK_img_conv : Convex ℝ (ProbabilityMeasure.toWeakDualBCF '' K) :=
    convex_image_toWeakDualBCF_of_convex_toMeasure hK_conv
  have hext_sub : (ProbabilityMeasure.toWeakDualBCF '' F).extremePoints ℝ ⊆
      ProbabilityMeasure.toWeakDualBCF '' K := by
    rintro w hw
    obtain ⟨μ, hμF, rfl⟩ := hw.1
    exact ⟨μ, herg μ hμF (isZdShiftErgodic_of_mem_extremePoints_face hF_sub hF_face hμF hw), rfl⟩
  have hKM := closure_convexHull_extremePoints hF_img_comp hF_img_conv
  have hsub_img : ProbabilityMeasure.toWeakDualBCF '' F ⊆
      ProbabilityMeasure.toWeakDualBCF '' K := by
    rw [← hKM]
    exact closure_minimal (convexHull_min hext_sub hK_img_conv) hK_img_closed
  intro μ hμF
  obtain ⟨ν, hνK, hνeq⟩ := hsub_img ⟨μ, hμF, rfl⟩
  exact injective_toWeakDualBCF hνeq ▸ hνK

end ErgodicKreinMilman

/-! ### 4. Box-Average Krylov–Bogoliubov Measures -/

section BoxAverage

variable {A : Type*} {d : ℕ}

/-- The uniform box-average `(1 / n^d) ∑_{v ∈ ergBox d n} (shift v)_* σ` of a probability
measure `σ` on `A^(ℤ^d)` (returning `σ` for `n = 0`). -/
noncomputable def zdBoxAvgMeasure [MeasurableSpace A]
    (σ : ProbabilityMeasure ((Fin d → ℤ) → A)) (n : ℕ) :
    ProbabilityMeasure ((Fin d → ℤ) → A) :=
  if hn : 1 ≤ n then
    ⟨((n ^ d : ℝ≥0∞)⁻¹) •
        ∑ v ∈ ergBox d n, (σ : Measure ((Fin d → ℤ) → A)).map (shift v), ⟨by
      have hne : (n ^ d : ℝ≥0∞) ≠ 0 := pow_ne_zero d (Nat.cast_ne_zero.mpr (by omega))
      have htop : (n ^ d : ℝ≥0∞) ≠ ⊤ := ENNReal.pow_ne_top (ENNReal.natCast_ne_top n)
      simp only [FunLike.coe_smul, Pi.smul_apply, smul_eq_mul, measure_finset_sum_apply]
      have hterm : ∀ v ∈ ergBox d n,
          ((σ : Measure ((Fin d → ℤ) → A)).map (shift v)) Set.univ = 1 := fun v _ ↦ by
        rw [Measure.map_apply (measurable_zdShift v) MeasurableSet.univ, Set.preimage_univ,
          measure_univ]
      rw [Finset.sum_congr rfl hterm, Finset.sum_const, card_ergBox, nsmul_eq_mul, mul_one,
        Nat.cast_pow, ENNReal.inv_mul_cancel hne htop]⟩⟩
  else σ

/-- Measure of a measurable set under `zdBoxAvgMeasure σ n` (`n ≥ 1`). -/
lemma zdBoxAvgMeasure_apply [MeasurableSpace A]
    (σ : ProbabilityMeasure ((Fin d → ℤ) → A)) {n : ℕ} (hn : 1 ≤ n)
    {s : Set ((Fin d → ℤ) → A)} (hs : MeasurableSet s) :
    (zdBoxAvgMeasure σ n : Measure ((Fin d → ℤ) → A)) s =
      ((n ^ d : ℝ≥0∞)⁻¹) *
        ∑ v ∈ ergBox d n, (σ : Measure ((Fin d → ℤ) → A)) (shift v ⁻¹' s) := by
  simp only [zdBoxAvgMeasure, hn, ↓reduceDIte, ProbabilityMeasure.coe_mk, FunLike.coe_smul,
    Pi.smul_apply, smul_eq_mul, measure_finset_sum_apply]
  congr 1
  exact Finset.sum_congr rfl fun v _ ↦ Measure.map_apply (measurable_zdShift v) hs

/-- Integral of a bounded continuous function against `zdBoxAvgMeasure σ n` (`n ≥ 1`). -/
theorem integral_zdBoxAvgMeasure [TopologicalSpace A] [MeasurableSpace A]
    [OpensMeasurableSpace ((Fin d → ℤ) → A)]
    (σ : ProbabilityMeasure ((Fin d → ℤ) → A)) {n : ℕ} (hn : 1 ≤ n)
    (f : ((Fin d → ℤ) → A) →ᵇ ℝ) :
    ∫ x, f x ∂(zdBoxAvgMeasure σ n : Measure ((Fin d → ℤ) → A)) =
      ((n ^ d : ℝ)⁻¹) *
        ∑ v ∈ ergBox d n, ∫ x, f (shift v x) ∂(σ : Measure ((Fin d → ℤ) → A)) := by
  simp only [zdBoxAvgMeasure, hn, ↓reduceDIte, ProbabilityMeasure.coe_mk]
  rw [integral_smul_measure, ENNReal.toReal_inv, ENNReal.toReal_pow, ENNReal.toReal_natCast,
    smul_eq_mul]
  congr 1
  rw [integral_finset_sum_measure _ _ (fun v _ ↦ by
    have : IsProbabilityMeasure ((σ : Measure ((Fin d → ℤ) → A)).map (shift v)) := ⟨by
      rw [Measure.map_apply (measurable_zdShift v) MeasurableSet.univ, Set.preimage_univ,
        measure_univ]⟩
    exact BoundedContinuousFunction.integrable _ f)]
  refine Finset.sum_congr rfl fun v _ ↦ ?_
  exact integral_map (measurable_zdShift v).aemeasurable f.continuous.aestronglyMeasurable

/-- If `σ` is supported on a subshift `X₀`, then so is `zdBoxAvgMeasure σ n`. -/
lemma zdBoxAvgMeasure_compl_eq_zero [TopologicalSpace A] [MeasurableSpace A]
    [OpensMeasurableSpace ((Fin d → ℤ) → A)]
    {X₀ : Subshift A (Fin d → ℤ)} {σ : ProbabilityMeasure ((Fin d → ℤ) → A)}
    (hσ : (σ : Measure _) X₀.carrierᶜ = 0) (n : ℕ) :
    (zdBoxAvgMeasure σ n : Measure _) X₀.carrierᶜ = 0 := by
  by_cases hn : 1 ≤ n
  · rw [zdBoxAvgMeasure_apply σ hn X₀.isClosed.measurableSet.compl]
    have hzero : ∀ v ∈ ergBox d n, (σ : Measure _) (shift v ⁻¹' X₀.carrierᶜ) = 0 := fun v _ ↦ by
      have hpre : shift v ⁻¹' X₀.carrierᶜ = X₀.carrierᶜ := by
        ext x
        simp only [Set.mem_preimage, Set.mem_compl_iff]
        refine not_congr ⟨fun hx ↦ ?_, fun hx ↦ X₀.mapsTo v hx⟩
        have h1 := X₀.mapsTo (-v) hx
        have h2 : shift (-v) (shift v x) = x := by
          ext u; simp [shift_apply, ← add_assoc]
        rwa [h2] at h1
      rw [hpre, hσ]
    rw [Finset.sum_congr rfl hzero, Finset.sum_const_zero, mul_zero]
  · simp [zdBoxAvgMeasure, hn, hσ]

/-- Symmetric difference bound: for fixed `u : Fin d → ℤ`, the fraction of points in `ergBox d n`
whose translate by `u` leaves `ergBox d n` tends to `0` as `n → ∞`. -/
private lemma tendsto_card_ergBox_sdiff_div_zero (u : Fin d → ℤ) :
    Tendsto (fun n : ℕ ↦
      ((ergBox d n \ (ergBox d n).image (· + u)).card : ℝ) / (n ^ d : ℝ)) atTop (𝓝 0) := by
  let M : ℕ := Finset.univ.sup fun i : Fin d ↦ (u i).natAbs
  have hinner : ∀ n ≥ 2 * M + 1,
      (ergBox d (n - 2 * M)).image (· + fun _ ↦ (M : ℤ)) ⊆
        ergBox d n ∩ (ergBox d n).image (· + u) := by
    intro n hn v hv
    obtain ⟨w, hw, rfl⟩ := Finset.mem_image.mp hv
    rw [mem_ergBox] at hw
    refine Finset.mem_inter.mpr ⟨mem_ergBox.mpr fun i ↦ ?_, ?_⟩
    · have := hw i; simp only [Pi.add_apply]; omega
    · refine Finset.mem_image.mpr ⟨(w + fun _ ↦ (M : ℤ)) - u, mem_ergBox.mpr fun i ↦ ?_,
        sub_add_cancel _ _⟩
      have hwi := hw i
      have hui : (u i).natAbs ≤ M :=
        Finset.le_sup (f := fun j : Fin d ↦ (u j).natAbs) (Finset.mem_univ i)
      have habs : |u i| = ((u i).natAbs : ℤ) := Int.abs_eq_natAbs (u i)
      simp only [Pi.sub_apply, Pi.add_apply]
      omega
  have hle : ∀ n ≥ 2 * M + 1,
      ((ergBox d n \ (ergBox d n).image (· + u)).card : ℝ) / (n ^ d : ℝ) ≤
        1 - (((n - 2 * M : ℕ) : ℝ) / (n : ℝ)) ^ d := by
    intro n hn
    have hcard_inter : (n - 2 * M) ^ d ≤ (ergBox d n ∩ (ergBox d n).image (· + u)).card := by
      have h1 := Finset.card_le_card (hinner n hn)
      rwa [Finset.card_image_of_injective _ (add_left_injective _), card_ergBox] at h1
    have hsdiff_add := Finset.card_sdiff_add_card_inter (ergBox d n) ((ergBox d n).image (· + u))
    have hcard_le : (ergBox d n \ (ergBox d n).image (· + u)).card ≤ n ^ d - (n - 2 * M) ^ d := by
      rw [card_ergBox] at hsdiff_add
      omega
    have hpow_le : (n - 2 * M) ^ d ≤ n ^ d := Nat.pow_le_pow_left (Nat.sub_le _ _) d
    have hn_pos : (0 : ℝ) < (n ^ d : ℝ) := pow_pos (Nat.cast_pos.mpr (by omega)) d
    calc
      ((ergBox d n \ (ergBox d n).image (· + u)).card : ℝ) / (n ^ d : ℝ)
          ≤ ((n ^ d - (n - 2 * M) ^ d : ℕ) : ℝ) / (n ^ d : ℝ) :=
        div_le_div_of_nonneg_right (Nat.cast_le.mpr hcard_le) hn_pos.le
      _ = ((n ^ d : ℝ) - ((n - 2 * M : ℕ) : ℝ) ^ d) / (n ^ d : ℝ) := by
        rw [Nat.cast_sub hpow_le, Nat.cast_pow, Nat.cast_pow]
      _ = 1 - (((n - 2 * M : ℕ) : ℝ) / (n : ℝ)) ^ d := by
        rw [sub_div, div_self hn_pos.ne', div_pow]
  have hlim : Tendsto (fun n : ℕ ↦ 1 - (((n - 2 * M : ℕ) : ℝ) / (n : ℝ)) ^ d) atTop (𝓝 0) := by
    have hratio : Tendsto (fun n : ℕ ↦ ((n - 2 * M : ℕ) : ℝ) / (n : ℝ)) atTop (𝓝 1) := by
      have h1 : Tendsto (fun n : ℕ ↦ (1 : ℝ) - (2 * M : ℝ) / (n : ℝ)) atTop (𝓝 1) := by
        simpa using (tendsto_const_nhds (x := (1 : ℝ))).sub
          ((tendsto_const_nhds (x := (2 * M : ℝ))).div_atTop tendsto_natCast_atTop_atTop)
      refine h1.congr' ?_
      filter_upwards [eventually_ge_atTop (2 * M + 1)] with n hn
      have hn0 : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
      rw [Nat.cast_sub (by omega), Nat.cast_mul, Nat.cast_ofNat, sub_div, div_self hn0]
    simpa using (tendsto_const_nhds (x := (1 : ℝ))).sub (hratio.pow d)
  refine squeeze_zero' (Eventually.of_forall fun n ↦ div_nonneg (Nat.cast_nonneg _)
    (pow_nonneg (Nat.cast_nonneg _) _)) ?_ hlim
  filter_upwards [eventually_ge_atTop (2 * M + 1)] with n hn
  exact hle n hn

/-- **Krylov–Bogoliubov cluster-point invariance**: any weak-$*$ cluster point of box-averaged
measures `n ↦ zdBoxAvgMeasure (σ n) n` as `n → ∞` is $\mathbb{Z}^d$-shift-invariant. -/
theorem mem_zdInvariantProb_of_mapClusterPt_zdBoxAvgMeasure [Finite A] [TopologicalSpace A]
    [DiscreteTopology A] [MeasurableSpace A] [BorelSpace A]
    {σ : ℕ → ProbabilityMeasure ((Fin d → ℤ) → A)}
    {μ : ProbabilityMeasure ((Fin d → ℤ) → A)}
    (hclust : MapClusterPt μ atTop (fun n ↦ zdBoxAvgMeasure (σ n) n)) :
    μ ∈ zdInvariantProb A d := by
  have : HasOuterApproxClosed ((Fin d → ℤ) → A) := hasOuterApproxClosed_zdShift
  rw [mem_zdInvariantProb_iff, isZdShiftInvariant_iff]
  intro u
  refine ⟨measurable_zdShift u, ext_of_forall_integral_eq_of_IsFiniteMeasure fun f ↦ ?_⟩
  rw [integral_map (measurable_zdShift u).aemeasurable f.continuous.aestronglyMeasurable]
  let fu : ((Fin d → ℤ) → A) →ᵇ ℝ := f.compContinuous ⟨shift u, continuous_zdShift u⟩
  have hdiff_tendsto : Tendsto (fun n : ℕ ↦
      |∫ x, fu x ∂(zdBoxAvgMeasure (σ n) n : Measure _) -
        ∫ x, f x ∂(zdBoxAvgMeasure (σ n) n : Measure _)|) atTop (𝓝 0) := by
    have hbound : ∀ n ≥ 1,
        |∫ x, fu x ∂(zdBoxAvgMeasure (σ n) n : Measure _) -
          ∫ x, f x ∂(zdBoxAvgMeasure (σ n) n : Measure _)| ≤
          2 * ‖f‖ * (((ergBox d n \ (ergBox d n).image (· + u)).card : ℝ) / (n ^ d : ℝ)) := by
      intro n hn
      rw [integral_zdBoxAvgMeasure (σ n) hn fu, integral_zdBoxAvgMeasure (σ n) hn f, ← mul_sub]
      let g : (Fin d → ℤ) → ℝ := fun v ↦ ∫ x, f (shift v x) ∂(σ n : Measure _)
      have hfu_eq : ∑ v ∈ ergBox d n, ∫ x, fu (shift v x) ∂(σ n : Measure _) =
          ∑ w ∈ (ergBox d n).image (· + u), g w := by
        rw [Finset.sum_image (fun v₁ _ v₂ _ h ↦ add_right_cancel h)]
        refine Finset.sum_congr rfl fun v _ ↦ ?_
        congr 1; ext x
        simp only [fu, BoundedContinuousFunction.compContinuous_apply, ContinuousMap.coe_mk]
        have hcomp : shift u (shift v x) = shift (v + u) x := by
          ext k; simp [shift_apply, add_comm, add_left_comm]
        rw [hcomp]
      rw [hfu_eq]
      let Aset : Finset (Fin d → ℤ) := (ergBox d n).image (· + u)
      let Bset : Finset (Fin d → ℤ) := ergBox d n
      have hsplit1 : ∑ w ∈ Aset, g w = ∑ w ∈ Aset ∩ Bset, g w + ∑ w ∈ Aset \ Bset, g w := by
        rw [add_comm, ← Finset.sum_union (Finset.disjoint_sdiff_inter Aset Bset),
          Finset.sdiff_union_inter]
      have hsplit2 : ∑ w ∈ Bset, g w = ∑ w ∈ Bset ∩ Aset, g w + ∑ w ∈ Bset \ Aset, g w := by
        rw [add_comm, ← Finset.sum_union (Finset.disjoint_sdiff_inter Bset Aset),
          Finset.sdiff_union_inter]
      have hsub_eq : ∑ w ∈ Aset, g w - ∑ w ∈ Bset, g w =
          ∑ w ∈ Aset \ Bset, g w - ∑ w ∈ Bset \ Aset, g w := by
        rw [hsplit1, hsplit2, Finset.inter_comm Bset Aset]; ring
      rw [hsub_eq]
      have hg_bdd : ∀ w, |g w| ≤ ‖f‖ := fun w ↦ by
        calc
          |g w| = ‖∫ x, f (shift w x) ∂(σ n : Measure ((Fin d → ℤ) → A))‖ :=
            (Real.norm_eq_abs _).symm
          _ ≤ ‖f‖ * (σ n : Measure ((Fin d → ℤ) → A)).real Set.univ :=
            norm_integral_le_of_norm_le_const (Eventually.of_forall fun x ↦
              BoundedContinuousFunction.norm_coe_le_norm f _)
          _ = ‖f‖ := by simp
      have hcard_eq : (Aset \ Bset).card = (Bset \ Aset).card := by
        have hAcard : Aset.card = Bset.card :=
          Finset.card_image_of_injective _ (add_left_injective u)
        have h1 := Finset.card_sdiff_add_card_inter Aset Bset
        have h2 := Finset.card_sdiff_add_card_inter Bset Aset
        rw [Finset.inter_comm Bset Aset, ← hAcard] at h2
        omega
      have htri : |∑ w ∈ Aset \ Bset, g w - ∑ w ∈ Bset \ Aset, g w| ≤
          2 * ‖f‖ * ((Bset \ Aset).card : ℝ) := by
        calc
          |∑ w ∈ Aset \ Bset, g w - ∑ w ∈ Bset \ Aset, g w|
              ≤ |∑ w ∈ Aset \ Bset, g w| + |∑ w ∈ Bset \ Aset, g w| := abs_sub _ _
          _ ≤ (∑ w ∈ Aset \ Bset, |g w|) + (∑ w ∈ Bset \ Aset, |g w|) :=
            add_le_add (Finset.abs_sum_le_sum_abs _ _) (Finset.abs_sum_le_sum_abs _ _)
          _ ≤ (∑ _w ∈ Aset \ Bset, ‖f‖) + (∑ _w ∈ Bset \ Aset, ‖f‖) :=
            add_le_add (Finset.sum_le_sum fun w _ ↦ hg_bdd w)
              (Finset.sum_le_sum fun w _ ↦ hg_bdd w)
          _ = 2 * ‖f‖ * ((Bset \ Aset).card : ℝ) := by
            rw [Finset.sum_const, Finset.sum_const, hcard_eq, nsmul_eq_mul]; ring
      have hnd_pos : (0 : ℝ) < (n ^ d : ℝ) := pow_pos (Nat.cast_pos.mpr (by omega)) d
      rw [abs_mul, abs_of_pos (inv_pos.mpr hnd_pos)]
      calc
        ((n ^ d : ℝ)⁻¹) * |∑ w ∈ Aset \ Bset, g w - ∑ w ∈ Bset \ Aset, g w|
            ≤ ((n ^ d : ℝ)⁻¹) * (2 * ‖f‖ * ((Bset \ Aset).card : ℝ)) :=
          mul_le_mul_of_nonneg_left htri (inv_nonneg.mpr hnd_pos.le)
        _ = 2 * ‖f‖ * (((Bset \ Aset).card : ℝ) / (n ^ d : ℝ)) := by ring
    refine squeeze_zero' (Eventually.of_forall fun _ ↦ abs_nonneg _)
      (eventually_ge_atTop 1 |>.mono hbound) ?_
    simpa using (tendsto_card_ergBox_sdiff_div_zero u).const_mul (2 * ‖f‖)
  have hcont : Continuous (fun ν : ProbabilityMeasure ((Fin d → ℤ) → A) ↦
      |∫ x, fu x ∂(ν : Measure ((Fin d → ℤ) → A)) -
        ∫ x, f x ∂(ν : Measure ((Fin d → ℤ) → A))|) :=
    ((ProbabilityMeasure.continuous_integral fu).sub
      (ProbabilityMeasure.continuous_integral f)).abs
  have hcl : ClusterPt
      |∫ x, fu x ∂(μ : Measure ((Fin d → ℤ) → A)) -
        ∫ x, f x ∂(μ : Measure ((Fin d → ℤ) → A))|
      (Filter.map (fun n ↦ |∫ x, fu x ∂(zdBoxAvgMeasure (σ n) n : Measure ((Fin d → ℤ) → A)) -
        ∫ x, f x ∂(zdBoxAvgMeasure (σ n) n : Measure ((Fin d → ℤ) → A))|) atTop) := by
    have h1 := hclust.map hcont.continuousAt tendsto_map
    simpa [Filter.map_map, Function.comp_def] using h1
  have heq0 : |∫ x, fu x ∂(μ : Measure ((Fin d → ℤ) → A)) -
      ∫ x, f x ∂(μ : Measure ((Fin d → ℤ) → A))| = 0 := by
    have hne : (𝓝 |∫ x, fu x ∂(μ : Measure ((Fin d → ℤ) → A)) -
        ∫ x, f x ∂(μ : Measure ((Fin d → ℤ) → A))| ⊓ 𝓝 (0 : ℝ)).NeBot :=
      Filter.NeBot.mono hcl (inf_le_inf_left _ hdiff_tendsto)
    exact eq_of_nhds_neBot hne
  exact sub_eq_zero.mp (abs_eq_zero.mp heq0)

/-- Every nonempty $\mathbb{Z}^d$-subshift admits at least one shift-invariant Borel probability
measure supported on it. -/
theorem zdInvariantProbOn_nonempty [Finite A] [TopologicalSpace A] [DiscreteTopology A]
    [MeasurableSpace A] [BorelSpace A]
    {X₀ : Subshift A (Fin d → ℤ)} (hX₀ : X₀.carrier.Nonempty) :
    (zdInvariantProbOn X₀).Nonempty := by
  obtain ⟨x₀, hx₀⟩ := hX₀
  let σ₀ : ProbabilityMeasure ((Fin d → ℤ) → A) := ⟨Measure.dirac x₀, inferInstance⟩
  have hσ₀ : (σ₀ : Measure _) X₀.carrierᶜ = 0 := by
    change Measure.dirac x₀ X₀.carrierᶜ = 0
    rw [Measure.dirac_apply' _ X₀.isClosed.measurableSet.compl]
    simp [hx₀]
  obtain ⟨μ, -, hclust⟩ := isCompact_univ.exists_clusterPt
    (f := Filter.map (fun n ↦ zdBoxAvgMeasure σ₀ n) atTop) (by simp)
  have hinv : μ ∈ zdInvariantProb A d :=
    mem_zdInvariantProb_of_mapClusterPt_zdBoxAvgMeasure hclust
  have hsupp : (μ : Measure _) X₀.carrierᶜ = 0 := by
    have hclosed := isClosed_probMeasure_compl_eq_zero_zd X₀.isClosed
    have hmem : ∀ n, zdBoxAvgMeasure σ₀ n ∈
        {ν : ProbabilityMeasure ((Fin d → ℤ) → A) | (ν : Measure _) X₀.carrierᶜ = 0} :=
      fun n ↦ zdBoxAvgMeasure_compl_eq_zero hσ₀ n
    exact hclosed.mem_of_mapClusterPt hclust (Eventually.of_forall hmem)
  exact ⟨μ, hinv, hsupp⟩

end BoxAverage

/-! ### 5. Misiurewicz Existence of Measures of Maximal Entropy -/

section MisiurewiczMME

variable {A : Type*} {d : ℕ}

/-- Concavity of finite-box partition entropy under uniform `ergBox d n` averaging. -/
private lemma setFamilyEntropy_zdBoxAvgMeasure_ge [Fintype A] [Nonempty A]
    [MeasurableSpace A] [DiscreteMeasurableSpace A]
    (σ : ProbabilityMeasure ((Fin d → ℤ) → A)) {n : ℕ} (hn : 1 ≤ n)
    (Λ : Finset (Fin d → ℤ)) :
    ((n ^ d : ℝ)⁻¹) * ∑ v ∈ ergBox d n,
        setFamilyEntropy ((σ : Measure _).map (shift v)) (boxPartition A d Λ) ≤
      setFamilyEntropy (zdBoxAvgMeasure σ n : Measure _) (boxPartition A d Λ) := by
  have hnd : (0 : ℝ) < (n ^ d : ℝ) := pow_pos (Nat.cast_pos.mpr (by omega)) d
  simp_rw [setFamilyEntropy_boxPartition]
  rw [Finset.sum_comm, Finset.mul_sum]
  refine Finset.sum_le_sum fun w _ ↦ ?_
  have hmeas_real : (zdBoxAvgMeasure σ n : Measure _).real (boxCylinder Λ w) =
      ∑ v ∈ ergBox d n, ((n ^ d : ℝ)⁻¹) *
        ((σ : Measure _).map (shift v)).real (boxCylinder Λ w) := by
    rw [measureReal_def, zdBoxAvgMeasure_apply σ hn (measurableSet_boxCylinder Λ w),
      ENNReal.toReal_mul, ENNReal.toReal_inv, ENNReal.toReal_pow, ENNReal.toReal_natCast,
      ENNReal.toReal_sum (fun v _ ↦ measure_ne_top _ _), Finset.mul_sum]
    refine Finset.sum_congr rfl fun v _ ↦ ?_
    rw [measureReal_def, Measure.map_apply (measurable_zdShift v) (measurableSet_boxCylinder Λ w)]
  rw [hmeas_real, Finset.mul_sum]
  have hj := Real.concaveOn_negMulLog.le_map_sum (t := ergBox d n)
    (w := fun _ ↦ (n ^ d : ℝ)⁻¹)
    (p := fun v ↦ ((σ : Measure _).map (shift v)).real (boxCylinder Λ w))
    (fun _ _ ↦ inv_nonneg.mpr hnd.le)
    (by rw [Finset.sum_const, card_ergBox, nsmul_eq_mul, Nat.cast_pow, mul_inv_cancel₀ hnd.ne'])
    (fun v _ ↦ Set.mem_Ici.mpr measureReal_nonneg)
  simpa [smul_eq_mul] using hj

/-- **Misiurewicz existence of a measure of maximal entropy**: every nonempty
$\mathbb{Z}^d$-subshift `X₀` carries a shift-invariant probability measure
`μ ∈ zdInvariantProbOn X₀` attaining `zdMeasureEntropy μ = zdTopEntropy X₀`. -/
theorem exists_zdMME_of_nonempty [Fintype A] [Nonempty A] [TopologicalSpace A] [DiscreteTopology A]
    [MeasurableSpace A] [BorelSpace A]
    {X₀ : Subshift A (Fin d → ℤ)} (hX₀ : X₀.carrier.Nonempty) :
    ∃ μ ∈ zdInvariantProbOn X₀,
      zdMeasureEntropy (μ : Measure ((Fin d → ℤ) → A)) = zdTopEntropy X₀ := by
  classical
  have hPn_ne : ∀ n : ℕ,
      (Finset.univ.filter fun w : ergBox d n → A ↦
        w ∈ zdBoxPatterns X₀.carrier (ergBox d n)).Nonempty := fun n ↦ by
    obtain ⟨w, hw⟩ := (zdBoxPatterns_nonempty_iff (S := X₀.carrier) (Λ := ergBox d n)).mpr hX₀
    exact ⟨w, Finset.mem_filter.mpr ⟨Finset.mem_univ w, hw⟩⟩
  let P : (n : ℕ) → Finset (ergBox d n → A) := fun n ↦
    Finset.univ.filter fun w ↦ w ∈ zdBoxPatterns X₀.carrier (ergBox d n)
  have hP_card : ∀ n, (P n).card = zdLanguageCard X₀ n := fun n ↦ by
    rw [zdLanguageCard_def, Nat.card_coe_set_eq]
    have hset : ((P n : Finset _) : Set (ergBox d n → A)) =
        zdBoxPatterns X₀.carrier (ergBox d n) := by
      ext w; simp [P]
    rw [← hset, Set.ncard_coe_finset]
  have hP_pos : ∀ n, 0 < (P n).card := fun n ↦ (hPn_ne n).card_pos
  have hex : ∀ (n : ℕ) (w : ergBox d n → A), w ∈ P n →
      ∃ x ∈ X₀.carrier, ∀ j : ergBox d n, x j.val = w j := fun n w hw ↦
    mem_zdBoxPatterns.mp (Finset.mem_filter.mp hw).2
  let pt : (n : ℕ) → (w : ergBox d n → A) → ((Fin d → ℤ) → A) := fun n w ↦
    if hw : w ∈ P n then Classical.choose (hex n w hw) else Classical.choose hX₀
  have hpt_mem : ∀ n w, pt n w ∈ X₀.carrier := fun n w ↦ by
    dsimp only [pt]
    split_ifs with hw
    · exact (Classical.choose_spec (hex n w hw)).1
    · exact Classical.choose_spec hX₀
  have hpt_pat : ∀ n w, w ∈ P n → ∀ j : ergBox d n, pt n w j.val = w j := fun n w hw ↦ by
    simp only [pt, hw, ↓reduceDIte]
    exact (Classical.choose_spec (hex n w hw)).2
  let σ : ℕ → ProbabilityMeasure ((Fin d → ℤ) → A) := fun n ↦
    ⟨(((P n).card : ℝ≥0∞)⁻¹) • ∑ w ∈ P n, Measure.dirac (pt n w), ⟨by
      have hne : ((P n).card : ℝ≥0∞) ≠ 0 := Nat.cast_ne_zero.mpr (hP_pos n).ne'
      simp [ENNReal.inv_mul_cancel hne (ENNReal.natCast_ne_top _)]⟩⟩
  have hσ_supp : ∀ n, (σ n : Measure _) X₀.carrierᶜ = 0 := fun n ↦ by
    simp only [σ, ProbabilityMeasure.coe_mk, FunLike.coe_smul, Pi.smul_apply, smul_eq_mul,
      measure_finset_sum_apply]
    have hzero : ∀ w ∈ P n, Measure.dirac (pt n w) X₀.carrierᶜ = 0 := fun w _ ↦ by
      rw [Measure.dirac_apply' _ X₀.isClosed.measurableSet.compl]
      simp [hpt_mem n w]
    rw [Finset.sum_congr rfl hzero, Finset.sum_const_zero, mul_zero]
  have hσ_ent : ∀ n,
      setFamilyEntropy (σ n : Measure _) (boxPartition A d (ergBox d n)) =
        Real.log (zdLanguageCard X₀ n) := fun n ↦ by
    rw [setFamilyEntropy_boxPartition, ← hP_card n]
    have hval : ∀ w : ergBox d n → A,
        (σ n : Measure _).real (boxCylinder (ergBox d n) w) =
          if w ∈ P n then ((P n).card : ℝ)⁻¹ else 0 := fun w ↦ by
      rw [measureReal_def]
      simp only [σ, ProbabilityMeasure.coe_mk, FunLike.coe_smul, Pi.smul_apply, smul_eq_mul,
        measure_finset_sum_apply]
      have hdir : ∀ u ∈ P n, Measure.dirac (pt n u) (boxCylinder (ergBox d n) w) =
          if u = w then 1 else 0 := fun u hu ↦ by
        rw [Measure.dirac_apply' _ (measurableSet_boxCylinder _ _)]
        by_cases huw : u = w
        · subst huw
          have hmem : pt n u ∈ boxCylinder (ergBox d n) u :=
            mem_boxCylinder.mpr (hpt_pat n u hu)
          simp [hmem]
        · have hnot : pt n u ∉ boxCylinder (ergBox d n) w := fun hmem ↦ huw <| by
            ext j; exact (hpt_pat n u hu j).symm.trans (mem_boxCylinder.mp hmem j)
          simp [huw, hnot]
      rw [Finset.sum_congr rfl hdir, Finset.sum_ite_eq']
      split_ifs with hw
      · simp
      · simp
    simp_rw [hval]
    have hsum : ∑ w : ergBox d n → A,
        Real.negMulLog (if w ∈ P n then ((P n).card : ℝ)⁻¹ else 0) =
        ∑ _w ∈ P n, Real.negMulLog (((P n).card : ℝ)⁻¹) := by
      rw [← Finset.sum_subset (Finset.subset_univ (P n))]
      · refine Finset.sum_congr rfl fun w hw ↦ by simp [hw]
      · intro w _ hw; simp [hw]
    rw [hsum, Finset.sum_const, nsmul_eq_mul, Real.negMulLog_def]
    dsimp only
    rw [Real.log_inv]
    have hne : ((P n).card : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (hP_pos n).ne'
    field_simp [hne]
  let μSeq : ℕ → ProbabilityMeasure ((Fin d → ℤ) → A) := fun n ↦ zdBoxAvgMeasure (σ n) n
  obtain ⟨μ, -, hclust⟩ := isCompact_univ.exists_clusterPt
    (f := Filter.map μSeq atTop) (by simp)
  have hμ_inv : μ ∈ zdInvariantProb A d :=
    mem_zdInvariantProb_of_mapClusterPt_zdBoxAvgMeasure hclust
  have hμ_supp : (μ : Measure _) X₀.carrierᶜ = 0 := by
    have hclosed := isClosed_probMeasure_compl_eq_zero_zd X₀.isClosed
    exact hclosed.mem_of_mapClusterPt hclust
      (Eventually.of_forall fun n ↦ zdBoxAvgMeasure_compl_eq_zero (hσ_supp n) n)
  have hμ_on : μ ∈ zdInvariantProbOn X₀ := ⟨hμ_inv, hμ_supp⟩
  refine ⟨μ, hμ_on, le_antisymm (zdMeasureEntropy_le_zdTopEntropy hX₀ hμ_inv hμ_supp) ?_⟩
  rw [zdMeasureEntropy_def]
  refine le_csInf ⟨_, ⟨1, Set.mem_Ici.mpr le_rfl, rfl⟩⟩ ?_
  rintro _ ⟨m, hm1, rfl⟩
  have hm_pos : 0 < m := lt_of_lt_of_le Nat.zero_lt_one hm1
  have hmd_pos : (0 : ℝ) < (m ^ d : ℝ) := pow_pos (Nat.cast_pos.mpr hm_pos) d
  have hstep : ∀ n ≥ 2 * m,
      Real.log (zdLanguageCard X₀ n) / (n ^ d : ℝ) ≤
        setFamilyEntropy (μSeq n : Measure _) (boxPartition A d (ergBox d m)) / (m ^ d : ℝ) +
          (1 - ((((n / m - 1) * m : ℕ) : ℝ) / (n : ℝ)) ^ d) * Real.log (Fintype.card A) := by
    intro n hn
    have hn1 : 1 ≤ n := by omega
    have hnd_pos : (0 : ℝ) < (n ^ d : ℝ) := pow_pos (Nat.cast_pos.mpr (by omega)) d
    set q : ℕ := n / m - 1
    have hqm_le : (q + 1) * m ≤ n := by
      have h1 : 1 ≤ n / m := Nat.div_pos (by omega) hm_pos
      have h2 : q + 1 = n / m := Nat.sub_add_cancel h1
      rw [h2]
      exact Nat.div_mul_le_self n m
    let tile : (Fin d → ℤ) → (Fin d → ℤ) → Finset (Fin d → ℤ) :=
      fun r u ↦ (ergBox d m).image (· + (r + fun i ↦ u i * (m : ℤ)))
    have htile_sub : ∀ r ∈ ergBox d m, ∀ u ∈ ergBox d q, tile r u ⊆ ergBox d n := by
      intro r hr u hu v hv
      obtain ⟨w, hw, rfl⟩ := Finset.mem_image.mp hv
      rw [mem_ergBox] at hr hu hw ⊢
      intro i
      have hri := hr i; have hui := hu i; have hwi := hw i
      have hm_int : (0 : ℤ) < m := Int.natCast_pos.mpr hm_pos
      have hqm_int : ((q : ℤ) + 1) * (m : ℤ) ≤ (n : ℤ) := by exact_mod_cast hqm_le
      dsimp only [Pi.add_apply]
      refine ⟨by nlinarith, ?_⟩
      nlinarith
    have htile_disj : ∀ r ∈ ergBox d m,
        ((ergBox d q : Set (Fin d → ℤ))).PairwiseDisjoint (tile r) := by
      intro r _ u₁ _ u₂ _ hne
      dsimp only [Function.onFun]
      rw [Finset.disjoint_left]
      intro v hv₁ hv₂
      obtain ⟨w₁, hw₁, rfl⟩ := Finset.mem_image.mp hv₁
      obtain ⟨w₂, hw₂, hw2⟩ := Finset.mem_image.mp hv₂
      apply hne; ext i
      have h1 := (mem_ergBox.mp hw₁) i
      have h2 := (mem_ergBox.mp hw₂) i
      have heqi : w₂ i + (r i + u₂ i * (m : ℤ)) = w₁ i + (r i + u₁ i * (m : ℤ)) :=
        congrFun hw2 i
      have hm_int : (0 : ℤ) < m := Int.natCast_pos.mpr hm_pos
      nlinarith
    have hshift_ent : ∀ v : Fin d → ℤ,
        setFamilyEntropy (σ n : Measure _) (boxPartition A d ((ergBox d m).image (· + v))) =
          setFamilyEntropy ((σ n : Measure _).map (shift v)) (boxPartition A d (ergBox d m)) := by
      intro v
      rw [setFamilyEntropy_boxPartition, setFamilyEntropy_boxPartition]
      let e : ((ergBox d m).image (· + v) → A) ≃ (ergBox d m → A) :=
        { toFun := fun w j ↦ w ⟨j.val + v, Finset.mem_image_of_mem _ j.property⟩
          invFun := fun w k ↦ w ⟨k.val - v, by
            obtain ⟨j, hj, hjk⟩ := Finset.mem_image.mp k.property
            rwa [← hjk, add_sub_cancel_right]⟩
          left_inv := fun w ↦ by ext k; simp [sub_add_cancel]
          right_inv := fun w ↦ by ext j; simp [add_sub_cancel_right] }
      refine Fintype.sum_equiv e _ _ fun w ↦ ?_
      congr 1
      rw [measureReal_def, measureReal_def,
        Measure.map_apply (measurable_zdShift v) (measurableSet_boxCylinder _ _)]
      congr 2
      ext x
      simp only [Set.mem_preimage, mem_boxCylinder, shift_apply, e]
      constructor
      · intro h j
        have h1 := h ⟨j.val + v, Finset.mem_image_of_mem _ j.property⟩
        rwa [add_comm v j.val]
      · intro h k
        obtain ⟨j, hj, hjk⟩ := Finset.mem_image.mp k.property
        have h1 := h ⟨j, hj⟩
        have hkj : k = ⟨j + v, Finset.mem_image_of_mem _ hj⟩ := Subtype.ext hjk.symm
        rw [hkj]
        rwa [add_comm v j] at h1
    have hr_bound : ∀ r ∈ ergBox d m,
        Real.log (zdLanguageCard X₀ n) ≤
          (∑ u ∈ ergBox d q,
            setFamilyEntropy ((σ n : Measure _).map (shift (r + fun i ↦ u i * (m : ℤ))))
              (boxPartition A d (ergBox d m))) +
          ((n ^ d - (q * m) ^ d : ℕ) : ℝ) * Real.log (Fintype.card A) := by
      intro r hr
      let cov : Finset (Fin d → ℤ) := (ergBox d q).biUnion (tile r)
      have hcov_sub : cov ⊆ ergBox d n :=
        Finset.biUnion_subset.mpr fun u hu ↦ htile_sub r hr u hu
      have hcov_card : cov.card = (q * m) ^ d := by
        rw [Finset.card_biUnion (htile_disj r hr)]
        have h1 : ∀ u ∈ ergBox d q, (tile r u).card = m ^ d := fun u _ ↦ by
          rw [Finset.card_image_of_injective _ (add_left_injective _), card_ergBox]
        rw [Finset.sum_congr rfl h1, Finset.sum_const, card_ergBox, smul_eq_mul, mul_pow]
      let rem : Finset (Fin d → ℤ) := ergBox d n \ cov
      have hrem_card : rem.card = n ^ d - (q * m) ^ d := by
        dsimp only [rem]
        have h1 := Finset.card_sdiff_add_card_eq_card hcov_sub
        rw [card_ergBox, hcov_card] at h1
        omega
      have hunion : ergBox d n = cov ∪ rem := (Finset.union_sdiff_of_subset hcov_sub).symm
      have hbi_gen : ∀ t : Finset (Fin d → ℤ),
          setFamilyEntropy (σ n : Measure _) (boxPartition A d (t.biUnion (tile r))) ≤
            ∑ u ∈ t, setFamilyEntropy (σ n : Measure _) (boxPartition A d (tile r u)) := by
        intro t
        induction t using Finset.induction with
        | empty =>
          have hempty : (∅ : Finset (Fin d → ℤ)).biUnion (tile r) = ∅ := by simp
          rw [hempty, Finset.sum_empty]
          have h0 : setFamilyEntropy (σ n : Measure _) (boxPartition A d ∅) = 0 := by
            have := setFamilyEntropy_le_log_card (σ n : Measure _)
              (isMeasurablePartition_boxPartition (A := A) d ∅)
            rw [card_boxPartition, Finset.card_empty, pow_zero, Nat.cast_one, Real.log_one] at this
            exact le_antisymm this (setFamilyEntropy_nonneg _ _)
          exact h0.le
        | insert a s ha ih =>
          rw [Finset.biUnion_insert, Finset.sum_insert ha]
          exact (setFamilyEntropy_boxPartition_union_le _ _ _).trans (add_le_add_right ih _)
      have hbi : setFamilyEntropy (σ n : Measure _) (boxPartition A d cov) ≤
          ∑ u ∈ ergBox d q,
            setFamilyEntropy (σ n : Measure _) (boxPartition A d (tile r u)) :=
        hbi_gen (ergBox d q)
      have hrem_le : setFamilyEntropy (σ n : Measure _) (boxPartition A d rem) ≤
          ((n ^ d - (q * m) ^ d : ℕ) : ℝ) * Real.log (Fintype.card A) := by
        have h1 := setFamilyEntropy_le_log_card (σ n : Measure _)
          (isMeasurablePartition_boxPartition (A := A) d rem)
        rw [card_boxPartition, hrem_card, Nat.cast_pow, Real.log_pow] at h1
        exact h1
      calc
        Real.log (zdLanguageCard X₀ n)
            = setFamilyEntropy (σ n : Measure _) (boxPartition A d (ergBox d n)) := (hσ_ent n).symm
        _ = setFamilyEntropy (σ n : Measure _) (boxPartition A d (cov ∪ rem)) := by rw [hunion]
        _ ≤ setFamilyEntropy (σ n : Measure _) (boxPartition A d cov) +
              setFamilyEntropy (σ n : Measure _) (boxPartition A d rem) :=
          setFamilyEntropy_boxPartition_union_le _ cov rem
        _ ≤ (∑ u ∈ ergBox d q,
              setFamilyEntropy (σ n : Measure _) (boxPartition A d (tile r u))) +
            ((n ^ d - (q * m) ^ d : ℕ) : ℝ) * Real.log (Fintype.card A) :=
          add_le_add hbi hrem_le
        _ = (∑ u ∈ ergBox d q,
              setFamilyEntropy ((σ n : Measure _).map (shift (r + fun i ↦ u i * (m : ℤ))))
                (boxPartition A d (ergBox d m))) +
            ((n ^ d - (q * m) ^ d : ℕ) : ℝ) * Real.log (Fintype.card A) := by
          congr 1; exact Finset.sum_congr rfl fun u _ ↦ hshift_ent _
    have hsum_r := Finset.sum_le_sum hr_bound
    rw [Finset.sum_const, card_ergBox, nsmul_eq_mul, Finset.sum_add_distrib, Finset.sum_const,
      card_ergBox, nsmul_eq_mul] at hsum_r
    let phi : (Fin d → ℤ) × (Fin d → ℤ) → (Fin d → ℤ) :=
      fun p ↦ p.1 + fun i ↦ p.2 i * (m : ℤ)
    have hphi_inj : Set.InjOn phi ((ergBox d m ×ˢ ergBox d q : Finset _) : Set _) := by
      rintro ⟨r₁, u₁⟩ h₁ ⟨r₂, u₂⟩ h₂ hEq
      simp only [Finset.coe_product, Set.mem_prod, Finset.mem_coe, mem_ergBox] at h₁ h₂
      have hm_int : (0 : ℤ) < m := Int.natCast_pos.mpr hm_pos
      have hu : u₁ = u₂ := by
        ext i
        have h1i := h₁.1 i; have h2i := h₂.1 i
        have hEq_i : r₁ i + u₁ i * (m : ℤ) = r₂ i + u₂ i * (m : ℤ) := congrFun hEq i
        nlinarith
      subst hu
      have hr : r₁ = r₂ := by
        ext i
        have hEq_i : r₁ i + u₁ i * (m : ℤ) = r₂ i + u₁ i * (m : ℤ) := congrFun hEq i
        linarith
      subst hr; rfl
    have hphi_maps : (ergBox d m ×ˢ ergBox d q).image phi ⊆ ergBox d n := by
      intro v hv
      obtain ⟨⟨r, u⟩, hru, rfl⟩ := Finset.mem_image.mp hv
      obtain ⟨hr, hu⟩ := Finset.mem_product.mp hru
      have h0 : (0 : Fin d → ℤ) ∈ ergBox d m := mem_ergBox.mpr fun _ ↦ by simp; omega
      have hmem : (0 : Fin d → ℤ) + phi (r, u) ∈ tile r u :=
        Finset.mem_image.mpr ⟨0, h0, rfl⟩
      simpa [zero_add] using htile_sub r hr u hu hmem
    have hdouble_le :
        ∑ r ∈ ergBox d m, ∑ u ∈ ergBox d q,
            setFamilyEntropy ((σ n : Measure _).map (shift (phi (r, u))))
              (boxPartition A d (ergBox d m)) ≤
          ∑ v ∈ ergBox d n,
            setFamilyEntropy ((σ n : Measure _).map (shift v))
              (boxPartition A d (ergBox d m)) := by
      rw [← Finset.sum_product']
      rw [← Finset.sum_image (f := fun v ↦ setFamilyEntropy ((σ n : Measure _).map (shift v))
        (boxPartition A d (ergBox d m))) (fun a ha b hb h ↦ hphi_inj ha hb h)]
      exact Finset.sum_le_sum_of_subset_of_nonneg hphi_maps fun v _ _ ↦
        setFamilyEntropy_nonneg _ _
    have hconc := setFamilyEntropy_zdBoxAvgMeasure_ge (σ n) hn1 (ergBox d m)
    have hconc' : ∑ v ∈ ergBox d n,
        setFamilyEntropy ((σ n : Measure _).map (shift v)) (boxPartition A d (ergBox d m)) ≤
        (n ^ d : ℝ) * setFamilyEntropy (μSeq n : Measure _) (boxPartition A d (ergBox d m)) := by
      have hmul := mul_le_mul_of_nonneg_left hconc hnd_pos.le
      rwa [← mul_assoc, mul_inv_cancel₀ hnd_pos.ne', one_mul] at hmul
    have hqm_pow : (q * m) ^ d ≤ n ^ d :=
      Nat.pow_le_pow_left (le_trans (Nat.mul_le_mul_right m (Nat.le_succ q)) hqm_le) d
    have hcast : ((n ^ d - (q * m) ^ d : ℕ) : ℝ) = (n ^ d : ℝ) - ((q * m : ℕ) : ℝ) ^ d := by
      rw [Nat.cast_sub hqm_pow, Nat.cast_pow, Nat.cast_pow]
    have hcomb : (m ^ d : ℝ) * Real.log (zdLanguageCard X₀ n) ≤
        (n ^ d : ℝ) * setFamilyEntropy (μSeq n : Measure _) (boxPartition A d (ergBox d m)) +
          (m ^ d : ℝ) * (((n ^ d : ℝ) - ((q * m : ℕ) : ℝ) ^ d) * Real.log (Fintype.card A)) := by
      have h1 : (m ^ d : ℝ) * Real.log (zdLanguageCard X₀ n) ≤
          (∑ r ∈ ergBox d m, ∑ u ∈ ergBox d q,
            setFamilyEntropy ((σ n : Measure _).map (shift (phi (r, u))))
              (boxPartition A d (ergBox d m))) +
          (m ^ d : ℝ) * (((n ^ d - (q * m) ^ d : ℕ) : ℝ) * Real.log (Fintype.card A)) := by
        simpa [Nat.cast_pow] using hsum_r
      rw [hcast] at h1
      linarith
    have hdiv := div_le_div_of_nonneg_right hcomb (mul_pos hmd_pos hnd_pos).le
    have hlhs : (m ^ d : ℝ) * Real.log (zdLanguageCard X₀ n) / ((m ^ d : ℝ) * (n ^ d : ℝ)) =
        Real.log (zdLanguageCard X₀ n) / (n ^ d : ℝ) := by
      field_simp [hmd_pos.ne', hnd_pos.ne']
    have hrhs : ((n ^ d : ℝ) *
          setFamilyEntropy (μSeq n : Measure _) (boxPartition A d (ergBox d m)) +
        (m ^ d : ℝ) * (((n ^ d : ℝ) - ((q * m : ℕ) : ℝ) ^ d) * Real.log (Fintype.card A))) /
        ((m ^ d : ℝ) * (n ^ d : ℝ)) =
        setFamilyEntropy (μSeq n : Measure _) (boxPartition A d (ergBox d m)) / (m ^ d : ℝ) +
          (1 - (((q * m : ℕ) : ℝ) / (n : ℝ)) ^ d) * Real.log (Fintype.card A) := by
      rw [div_pow]
      field_simp [hmd_pos.ne', hnd_pos.ne']
    rw [hlhs, hrhs] at hdiv
    exact hdiv
  have hrem_zero : Tendsto (fun n : ℕ ↦
      (1 - ((((n / m - 1) * m : ℕ) : ℝ) / (n : ℝ)) ^ d) * Real.log (Fintype.card A))
      atTop (𝓝 0) := by
    have hrat : Tendsto (fun n : ℕ ↦ (((n / m - 1) * m : ℕ) : ℝ) / (n : ℝ)) atTop (𝓝 1) := by
      rw [tendsto_iff_norm_sub_tendsto_zero]
      refine squeeze_zero_norm' (a := fun n : ℕ ↦ (2 * m : ℝ) / (n : ℝ)) ?_ ?_
      · filter_upwards [eventually_ge_atTop (2 * m)] with n hn
        have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (by omega)
        have h1 : 1 ≤ n / m := Nat.div_pos (by omega) hm_pos
        have hle1 : (n / m - 1) * m ≤ n :=
          le_trans (Nat.mul_le_mul_right m (Nat.sub_le _ _)) (Nat.div_mul_le_self n m)
        have hlt2 : n < (n / m - 1) * m + 2 * m := by
          have hadd : (n / m - 1) * m + m = (n / m) * m := by
            rw [← Nat.succ_mul, Nat.succ_eq_add_one, Nat.sub_add_cancel h1]
          have := Nat.lt_div_mul_add (a := n) hm_pos
          omega
        rw [Real.norm_eq_abs, abs_norm, Real.norm_eq_abs, abs_le]
        constructor
        · rw [div_sub_one hn_pos.ne', le_div_iff₀ hn_pos, neg_mul, div_mul_cancel₀ _ hn_pos.ne']
          have : (n : ℝ) < (((n / m - 1) * m : ℕ) : ℝ) + (2 * m : ℝ) := by exact_mod_cast hlt2
          linarith
        · rw [div_sub_one hn_pos.ne']
          refine div_le_div_of_nonneg_right ?_ hn_pos.le
          have : (((n / m - 1) * m : ℕ) : ℝ) ≤ (n : ℝ) := by exact_mod_cast hle1
          linarith [show (0 : ℝ) ≤ 2 * m by positivity]
      · simpa using (tendsto_const_nhds (x := (2 * m : ℝ))).div_atTop tendsto_natCast_atTop_atTop
    simpa using ((tendsto_const_nhds (x := (1 : ℝ))).sub (hrat.pow d)).mul_const
      (Real.log (Fintype.card A))
  let l : Filter ℕ := atTop ⊓ Filter.comap μSeq (𝓝 μ)
  have hl_ne : l.NeBot := Filter.inf_neBot_iff.mpr fun U hU V hV ↦ by
    obtain ⟨W, hW_nhds, hW_sub⟩ := Filter.mem_comap.mp hV
    have hmem : W ∩ μSeq '' U ∈ 𝓝 μ ⊓ Filter.map μSeq atTop :=
      Filter.inter_mem_inf hW_nhds (Filter.image_mem_map hU)
    obtain ⟨y, hyW, n, hnU, rfl⟩ := hclust.nonempty_of_mem hmem
    exact ⟨n, hnU, hW_sub hyW⟩
  have hl_le : l ≤ atTop := inf_le_left
  have hμ_l : Tendsto μSeq l (𝓝 μ) := tendsto_comap.mono_left inf_le_right
  have hL_l : Tendsto (fun n : ℕ ↦ Real.log (zdLanguageCard X₀ n) / (n ^ d : ℝ)) l
      (𝓝 (zdTopEntropy X₀)) :=
    (tendsto_log_zdLanguageCard_div_zdTopEntropy hX₀).mono_left hl_le
  have hR_l : Tendsto (fun n : ℕ ↦
      setFamilyEntropy (μSeq n : Measure _) (boxPartition A d (ergBox d m)) / (m ^ d : ℝ) +
        (1 - ((((n / m - 1) * m : ℕ) : ℝ) / (n : ℝ)) ^ d) * Real.log (Fintype.card A)) l
      (𝓝 (setFamilyEntropy (μ : Measure _) (boxPartition A d (ergBox d m)) / (m ^ d : ℝ))) := by
    have h1 := (((continuous_setFamilyEntropy_boxPartition (ergBox d m)).div_const
      (m ^ d : ℝ)).tendsto μ).comp hμ_l
    simpa using h1.add (hrem_zero.mono_left hl_le)
  exact le_of_tendsto_of_tendsto hL_l hR_l (hl_le ((eventually_ge_atTop (2 * m)).mono hstep))

/-- **$\mathbb{Z}^d$ subshift variational principle (entropy)**: for every nonempty subshift `X₀`,
`zdTopEntropy X₀ = sSup (zdMeasureEntropy ∘ (↑) '' zdInvariantProbOn X₀)`. -/
theorem zdTopEntropy_eq_sSup_zdMeasureEntropy [Fintype A] [Nonempty A]
    [TopologicalSpace A] [DiscreteTopology A] [MeasurableSpace A] [BorelSpace A]
    {X₀ : Subshift A (Fin d → ℤ)} (hX₀ : X₀.carrier.Nonempty) :
    zdTopEntropy X₀ =
      sSup ((fun μ : ProbabilityMeasure ((Fin d → ℤ) → A) ↦
        zdMeasureEntropy (μ : Measure ((Fin d → ℤ) → A))) '' zdInvariantProbOn X₀) := by
  obtain ⟨μ₀, hμ₀_on, hμ₀_ent⟩ := exists_zdMME_of_nonempty hX₀
  refine le_antisymm ?_ ?_
  · rw [← hμ₀_ent]
    refine le_csSup ⟨zdTopEntropy X₀, ?_⟩ ⟨μ₀, hμ₀_on, rfl⟩
    rintro _ ⟨μ, ⟨hinv, hsupp⟩, rfl⟩
    exact zdMeasureEntropy_le_zdTopEntropy hX₀ hinv hsupp
  · refine csSup_le ⟨_, ⟨μ₀, hμ₀_on, rfl⟩⟩ ?_
    rintro _ ⟨μ, ⟨hinv, hsupp⟩, rfl⟩
    exact zdMeasureEntropy_le_zdTopEntropy hX₀ hinv hsupp

end MisiurewiczMME

end Dynamics
