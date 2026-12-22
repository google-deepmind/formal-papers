module

public import PaperLib.Dynamics.Ergodic.TempelmanErgodic.Basic
public import PaperLib.Probability.PointProcess.StationaryPalm.Shift
public import PaperLib.Probability.PointProcess.StationaryPalm.Stationarity
public import TauCeti.Probability.PointProcess.Poisson.Basic

import PaperLib.Probability.StochasticGeometry.CampbellMecke.Basic
import Mathlib.MeasureTheory.Measure.MeasuredSets
import Mathlib.MeasureTheory.SetAlgebra
import TauCeti.Probability.PointProcess.Poisson.Independence

/-!
# Spatial Shift Mixing and Ergodicity of Poisson Random Measures

Strong shift mixing, invariant 0–1 law, and ergodicity for stationary marked and unmarked Poisson
random measures on finite-dimensional real inner product spaces, with witnesses on `ℝ`.

## Main declarations

- `ProbabilityTheory.tendsto_poissonLaw_prod_inter_preimage_markedShift`,
  `ProbabilityTheory.poissonLaw_prod_eq_zero_or_one_of_markedShift_invariant`,
  `ProbabilityTheory.isErgodicAddAction_markedShift_poissonLaw_prod`
- `ProbabilityTheory.tendsto_poissonLaw_inter_preimage_shift`,
  `ProbabilityTheory.isErgodicAddAction_shift_poissonLaw`
- `ProbabilityTheory.isErgodicAddAction_markedShift_poissonLaw_real`,
  `ProbabilityTheory.not_isErgodicAddAction_markedShift_mixture_real`

## References

* Daley and Vere-Jones, *An Introduction to the Theory of Point Processes*, Vol. II, 2008.
* Last and Penrose, *Lectures on the Poisson Process*, Cambridge University Press, 2018.
* Thomas van der Jagt, Geurt Jongbloed, Martina Vittorietti, *Inverting Poisson-Laguerre
  tessellations*, arXiv:2606.02065 (2026) (source licensed under CC BY 4.0).
-/

@[expose] public section

noncomputable section

open Filter Function MeasureTheory PaperLib.MeasureTheory Set
open TauCeti.Probability
open scoped ENNReal NNReal Pointwise Topology symmDiff

namespace ProbabilityTheory
private lemma measurableSet_eval {α : Type*} [MeasurableSpace α] {k : ℕ}
    {S : Fin k → Set α} (hS : ∀ i, MeasurableSet (S i)) {B : Set (Fin k → ℝ≥0∞)}
    (hB : MeasurableSet B) : MeasurableSet {μ : Measure α | (fun i ↦ μ (S i)) ∈ B} :=
  hB.preimage (measurable_pi_iff.mpr fun i ↦ Measure.measurable_coe (hS i))

private def boundedEvalSets (E M : Type*) [NormedAddCommGroup E] [MeasurableSpace E]
    [MeasurableSpace M] : Set (Set (Measure (E × M))) :=
  {D | ∃ (k : ℕ) (R : ℝ) (S : Fin k → Set (E × M)) (B : Set (Fin k → ℝ≥0∞)),
    (∀ i, MeasurableSet (S i) ∧ S i ⊆ Metric.closedBall (0 : E) R ×ˢ univ) ∧
      MeasurableSet B ∧ D = {μ | (fun i ↦ μ (S i)) ∈ B}}

private lemma isSetAlgebra_boundedEvalSets (E M : Type*) [NormedAddCommGroup E]
    [MeasurableSpace E] [MeasurableSpace M] : IsSetAlgebra (boundedEvalSets E M) where
  empty_mem := ⟨0, 0, finZeroElim, ∅, fun i ↦ i.elim0, MeasurableSet.empty, by ext; simp⟩
  compl_mem := fun _ ⟨k, R, S, B, hS, hB, hD⟩ ↦
    ⟨k, R, S, Bᶜ, hS, hB.compl, by ext; simp [hD]⟩
  union_mem := by
    rintro _ _ ⟨k₁, R₁, S₁, B₁, hS₁, hB₁, rfl⟩ ⟨k₂, R₂, S₂, B₂, hS₂, hB₂, rfl⟩
    let p₁ : (Fin (k₁ + k₂) → ℝ≥0∞) → Fin k₁ → ℝ≥0∞ := fun v i ↦ v (Fin.castAdd k₂ i)
    let p₂ : (Fin (k₁ + k₂) → ℝ≥0∞) → Fin k₂ → ℝ≥0∞ := fun v i ↦ v (Fin.natAdd k₁ i)
    refine ⟨k₁ + k₂, max R₁ R₂, Fin.append S₁ S₂, p₁ ⁻¹' B₁ ∪ p₂ ⁻¹' B₂, Fin.addCases
      (fun i ↦ by simpa only [Fin.append_left] using ⟨(hS₁ i).1, (hS₁ i).2.trans
        (prod_mono (Metric.closedBall_subset_closedBall (le_max_left _ _)) Subset.rfl)⟩)
      (fun i ↦ by simpa only [Fin.append_right] using ⟨(hS₂ i).1, (hS₂ i).2.trans
        (prod_mono (Metric.closedBall_subset_closedBall (le_max_right _ _)) Subset.rfl)⟩),
      ((measurable_pi_iff.mpr fun _ ↦ measurable_pi_apply _) hB₁).union
        ((measurable_pi_iff.mpr fun _ ↦ measurable_pi_apply _) hB₂), by ext; simp [p₁, p₂]⟩

private lemma measurableSpace_measure_eq_generateFrom_boundedEvalSets (E M : Type*)
    [NormedAddCommGroup E] [MeasurableSpace E] [OpensMeasurableSpace E] [MeasurableSpace M] :
    (Measure.instMeasurableSpace : MeasurableSpace (Measure (E × M))) =
      MeasurableSpace.generateFrom (boundedEvalSets E M) := by
  refine le_antisymm ?_ (MeasurableSpace.generateFrom_le fun _ ⟨_, _, _, _, hS, hB, hD⟩ ↦
    hD ▸ measurableSet_eval (fun i ↦ (hS i).1) hB)
  have hid : Measurable[MeasurableSpace.generateFrom (boundedEvalSets E M)]
      (id : Measure (E × M) → Measure (E × M)) := Measure.measurable_measure.mpr fun T hT ↦ by
    let Tn (n : ℕ) : Set (E × M) := T ∩ (Metric.closedBall 0 (n : ℝ) ×ˢ univ)
    have hsup : (fun μ : Measure (E × M) ↦ (id μ) T) = fun μ ↦ ⨆ n : ℕ, μ (Tn n) := by
      ext μ; have hun : (⋃ n, Tn n) = T := by
        ext ⟨x, _⟩; simpa [Tn, dist_zero_right] using fun _ ↦ exists_nat_ge ‖x‖
      exact hun ▸ Monotone.measure_iUnion fun _ _ hmn ↦ inter_subset_inter_right _
        (prod_mono (Metric.closedBall_subset_closedBall (Nat.cast_le.mpr hmn)) Subset.rfl)
    exact hsup ▸ Measurable.iSup fun n s hs ↦ MeasurableSpace.measurableSet_generateFrom
      ⟨1, n, fun _ ↦ Tn n, {v : Fin 1 → ℝ≥0∞ | v 0 ∈ s},
        fun _ ↦ ⟨hT.inter (measurableSet_closedBall.prod MeasurableSet.univ), inter_subset_right⟩,
        (measurable_pi_apply (0 : Fin 1)) hs, by ext; rfl⟩
  simpa only [MeasurableSpace.comap_id] using hid.comap_le

private lemma boundedEvalSet_indep_markedShift {E M : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    [MeasurableSpace M] {Λ : Measure E} [IsFiniteMeasureOnCompacts Λ] [Λ.IsAddRightInvariant]
    {ν : Measure M} [SigmaFinite ν] {D₁ D₂ : Set (Measure (E × M))}
    (hD₁ : D₁ ∈ boundedEvalSets E M) (hD₂ : D₂ ∈ boundedEvalSets E M) :
    ∃ R : ℝ, ∀ x : E, R < ‖x‖ →
      (Λ.prod ν).poissonLaw (D₁ ∩ Measure.markedShift x ⁻¹' D₂) =
        (Λ.prod ν).poissonLaw D₁ * (Λ.prod ν).poissonLaw D₂ := by
  rcases hD₁ with ⟨k₁, R₁, S₁, B₁, hS₁, hB₁, rfl⟩; rcases hD₂ with ⟨k₂, R₂, S₂, B₂, hS₂, hB₂, rfl⟩
  refine ⟨max R₁ 0 + max R₂ 0, fun x hx ↦ ?_⟩
  let A₁ : Set (E × M) := Metric.closedBall (0 : E) (max R₁ 0) ×ˢ univ
  have hA₁ : MeasurableSet A₁ := measurableSet_closedBall.prod MeasurableSet.univ
  let f : E × M → E × M := fun p ↦ (p.1 - x, p.2)
  have hf : Measurable f := (measurable_fst.sub_const x).prodMk measurable_snd
  let E₁ : Set (Measure (E × M)) := {η | (fun i ↦ η (S₁ i)) ∈ B₁}
  let E₂ : Set (Measure (E × M)) := {η | (fun i ↦ η (f ⁻¹' S₂ i)) ∈ B₂}
  have hpre₁ : (fun μ : Measure (E × M) ↦ μ.restrict A₁) ⁻¹' E₁ = E₁ := by
    ext μ; simp only [mem_preimage, mem_ofPred_eq, E₁]
    suffices (fun i ↦ (μ.restrict A₁) (S₁ i)) = fun i ↦ μ (S₁ i) by rw [this]
    ext i; rw [Measure.restrict_apply (hS₁ i).1, inter_eq_left.mpr ((hS₁ i).2.trans
      (prod_mono (Metric.closedBall_subset_closedBall (le_max_left _ _)) Subset.rfl))]
  have hpre₂ : (fun μ : Measure (E × M) ↦ μ.restrict A₁ᶜ) ⁻¹' E₂ =
      Measure.markedShift x ⁻¹' {μ | (fun i ↦ μ (S₂ i)) ∈ B₂} := by
    ext μ; simp only [mem_preimage, mem_ofPred_eq, E₂]
    suffices (fun i ↦ (μ.restrict A₁ᶜ) (f ⁻¹' S₂ i)) =
        fun i ↦ (μ.markedShift x) (S₂ i) by rw [this]
    ext i; have hsub : f ⁻¹' S₂ i ⊆ A₁ᶜ := fun p hp hp1 ↦ by
      have hp2 := (hS₂ i).2 hp
      simp only [f, mem_prod, Metric.mem_closedBall, dist_zero_right, mem_univ,
        and_true, A₁] at hp1 hp2
      linarith [by simpa [sub_sub_cancel] using norm_sub_le p.1 (p.1 - x),
        le_max_left R₁ 0, le_max_left R₂ 0]
    rw [Measure.restrict_apply (hf (hS₂ i).1), inter_eq_left.mpr hsub, Measure.markedShift_apply]
  have hind := (indepFun_iff_measure_inter_preimage_eq_mul.mp
    ((isPoissonRandomMeasure_poissonLaw (Λ.prod ν)).indepFun_restrict hA₁ hA₁.compl
      disjoint_compl_right)) E₁ E₂ (measurableSet_eval (fun i ↦ (hS₁ i).1) hB₁)
    (measurableSet_eval (fun i ↦ hf (hS₂ i).1) hB₂)
  simp only [id_eq, hpre₁, hpre₂] at hind
  rw [hind, ← Measure.map_apply (Measure.measurable_markedShift x)
    (measurableSet_eval (fun i ↦ (hS₂ i).1) hB₂), ← (isStationaryMarkedMeasureLaw_iff.mp
    (isStationaryMarkedMeasureLaw_poissonLaw_prod Λ ν) x).symm]

private lemma abs_measureReal_sub_le {α : Type*} [MeasurableSpace α]
    {μ : Measure α} [IsFiniteMeasure μ] (A B : Set α) : |μ.real A - μ.real B| ≤ μ.real (B ∆ A) :=
  have h (X Y : Set α) : μ.real X - μ.real Y ≤ μ.real (X ∆ Y) := by
    linarith [(measureReal_mono (fun _ hx ↦ by simp only [mem_union, mem_symmDiff]; tauto)
      (measure_ne_top μ _) : μ.real X ≤ μ.real (Y ∪ (X ∆ Y))).trans (measureReal_union_le _ _)]
  abs_sub_le_iff.mpr ⟨symmDiff_comm A B ▸ h A B, h B A⟩

/-- **Strong shift mixing of marked Poisson laws**: for any measurable events `A, B` on
`Measure (E × M)`, `(Λ.prod ν).poissonLaw (A ∩ markedShift x ⁻¹' B)` converges to
`Q A * Q B` along `cocompact E`. -/
theorem tendsto_poissonLaw_prod_inter_preimage_markedShift {E M : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    [MeasurableSpace M] {Λ : Measure E} [IsFiniteMeasureOnCompacts Λ] [Λ.IsAddRightInvariant]
    {ν : Measure M} [SigmaFinite ν] {A B : Set (Measure (E × M))}
    (hA : MeasurableSet A) (hB : MeasurableSet B) :
    Tendsto (fun x : E ↦ (Λ.prod ν).poissonLaw (A ∩ Measure.markedShift x ⁻¹' B))
      (cocompact E) (𝓝 ((Λ.prod ν).poissonLaw A * (Λ.prod ν).poissonLaw B)) := by
  let Q := (Λ.prod ν).poissonLaw
  have hreal : Tendsto (fun x : E ↦ Q.real (A ∩ Measure.markedShift x ⁻¹' B))
      (cocompact E) (𝓝 (Q.real A * Q.real B)) := by
    rw [Metric.tendsto_nhds]; intro ε hε
    have happrox {S : Set (Measure (E × M))} (hS : MeasurableSet S) :
        ∃ D ∈ boundedEvalSets E M, Q.real (D ∆ S) < ε / 4 := by
      obtain ⟨D, hD, hDS⟩ := exists_measure_symmDiff_lt_of_generateFrom_isSetRing (μ := Q)
        (isSetAlgebra_boundedEvalSets E M).isSetRing ⟨{univ}, countable_singleton _,
          fun _ h ↦ h ▸ (isSetAlgebra_boundedEvalSets E M).univ_mem, by simp⟩
        (measurableSpace_measure_eq_generateFrom_boundedEvalSets E M) hS
        (ENNReal.ofReal_pos.mpr (by positivity) : 0 < ENNReal.ofReal (ε / 4))
      exact ⟨D, hD, by
        rw [Measure.real_def]; simpa [ENNReal.toReal_ofReal (by positivity : 0 ≤ ε / 4)] using
          ENNReal.toReal_strict_mono ENNReal.ofReal_ne_top hDS⟩
    obtain ⟨D₁, hD₁, hD₁A⟩ := happrox hA; obtain ⟨D₂, hD₂, hD₂B⟩ := happrox hB
    obtain ⟨R, hR⟩ := boundedEvalSet_indep_markedShift (Λ := Λ) (ν := ν) hD₁ hD₂
    filter_upwards [(isCompact_closedBall (0 : E) (max R 0)).compl_mem_cocompact] with x hx
    have hRx : R < ‖x‖ := (le_max_left R 0).trans_lt (by
      simpa only [mem_compl_iff, Metric.mem_closedBall, dist_zero_right, not_le] using hx)
    have hD₂_m : MeasurableSet D₂ := (measurableSpace_measure_eq_generateFrom_boundedEvalSets
      E M).symm ▸ MeasurableSpace.measurableSet_generateFrom hD₂
    have hmp : MeasurePreserving (Measure.markedShift x) Q Q := ⟨Measure.measurable_markedShift x,
      isStationaryMarkedMeasureLaw_iff.mp (isStationaryMarkedMeasureLaw_poissonLaw_prod Λ ν) x⟩
    have h1 : |Q.real (A ∩ Measure.markedShift x ⁻¹' B) - Q.real D₁ * Q.real D₂| ≤
        Q.real (D₁ ∆ A) + Q.real (D₂ ∆ B) := by
      have hsub : (D₁ ∩ Measure.markedShift x ⁻¹' D₂) ∆ (A ∩ Measure.markedShift x ⁻¹' B) ⊆
          (D₁ ∆ A) ∪ (Measure.markedShift x ⁻¹' (D₂ ∆ B)) := fun _ h ↦ by
        simp only [mem_union, mem_symmDiff, mem_inter_iff, mem_preimage] at h ⊢; tauto
      have hle := (abs_measureReal_sub_le (μ := Q) _ _).trans ((measureReal_mono hsub
        (measure_ne_top Q _)).trans (measureReal_union_le _ _))
      rwa [hmp.measureReal_preimage (hD₂_m.symmDiff hB).nullMeasurableSet,
        Measure.real_def (s := D₁ ∩ _), hR x hRx, ENNReal.toReal_mul] at hle
    have h3 : |Q.real A * Q.real B - Q.real D₁ * Q.real D₂| ≤
        Q.real (D₁ ∆ A) + Q.real (D₂ ∆ B) := by
      have := abs_le.mp (abs_measureReal_sub_le (μ := Q) A D₁)
      have := abs_le.mp (abs_measureReal_sub_le (μ := Q) B D₂)
      have := measureReal_nonneg (μ := Q) (s := B); have := measureReal_le_one (μ := Q) (s := B)
      have := measureReal_nonneg (μ := Q) (s := D₁); have := measureReal_le_one (μ := Q) (s := D₁)
      exact abs_le.mpr ⟨by nlinarith, by nlinarith⟩
    exact Real.dist_eq _ _ ▸ (abs_sub_le _ (Q.real D₁ * Q.real D₂) _).trans_lt
      (by linarith [abs_sub_comm (Q.real D₁ * Q.real D₂) (Q.real A * Q.real B)])
  simpa only [Measure.real, ENNReal.ofReal_toReal (measure_ne_top Q _), ENNReal.ofReal_mul
    ENNReal.toReal_nonneg] using ENNReal.tendsto_ofReal hreal

private lemma ergodic_zero_or_one_of_mixing {E α : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [Nontrivial E] [MeasurableSpace α] {Q : Measure α} [IsProbabilityMeasure Q]
    {T : E → α → α} (hT : ∀ x, Measurable (T x))
    (hmix : ∀ ⦃A B : Set α⦄, MeasurableSet A → MeasurableSet B →
      Tendsto (fun x : E ↦ Q (A ∩ T x ⁻¹' B)) (cocompact E) (𝓝 (Q A * Q B)))
    {A : Set α} (hA : MeasurableSet A) (hinv : ∀ x : E, Q (A ∆ (T x ⁻¹' A)) = 0) :
    Q A = 0 ∨ Q A = 1 := by
  have : NeBot (cocompact E) := Filter.cocompact_neBot_iff.mpr inferInstance
  have hsq : Q A = Q A * Q A := tendsto_nhds_unique (tendsto_const_nhds.congr fun x ↦
    (by simpa [measure_mono_null (fun _ hx ↦ Or.inl hx) (hinv x)] using
      measure_inter_add_sdiff (μ := Q) A (hT x hA) : Q (A ∩ T x ⁻¹' A) = Q A).symm) (hmix hA hA)
  have hsq_real : Q.real A = Q.real A * Q.real A := by
    simpa [Measure.real, ENNReal.toReal_mul] using congrArg ENNReal.toReal hsq
  rcases mul_eq_zero.mp (by linarith : Q.real A * (1 - Q.real A) = 0) with h0 | h1
  · exact Or.inl (((ENNReal.toReal_eq_zero_iff _).mp h0).resolve_right (measure_ne_top Q _))
  · exact Or.inr ((ENNReal.toReal_eq_one_iff (Q A)).mp (by rw [Measure.real_def] at h1; linarith))

/-- **Ergodic 0–1 law for marked Poisson laws** on nontrivial finite-dimensional spaces. -/
theorem poissonLaw_prod_eq_zero_or_one_of_markedShift_invariant {E M : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    [Nontrivial E] [MeasurableSpace M] {Λ : Measure E} [IsFiniteMeasureOnCompacts Λ]
    [Λ.IsAddRightInvariant] {ν : Measure M} [SigmaFinite ν] {A : Set (Measure (E × M))}
    (hA : MeasurableSet A)
    (hinv : ∀ x : E, (Λ.prod ν).poissonLaw (A ∆ (Measure.markedShift x ⁻¹' A)) = 0) :
    (Λ.prod ν).poissonLaw A = 0 ∨ (Λ.prod ν).poissonLaw A = 1 :=
  ergodic_zero_or_one_of_mixing Measure.measurable_markedShift
    (fun _ _ h1 h2 ↦ tendsto_poissonLaw_prod_inter_preimage_markedShift h1 h2) hA hinv

/-- **Ergodicity of marked spatial shift** on `(Λ.prod ν).poissonLaw`. -/
theorem isErgodicAddAction_markedShift_poissonLaw_prod {E M : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    [Nontrivial E] [MeasurableSpace M] {Λ : Measure E} [IsFiniteMeasureOnCompacts Λ]
    [Λ.IsAddRightInvariant] {ν : Measure M} [SigmaFinite ν] :
    IsErgodicAddAction (fun (x : E) (μ : Measure (E × M)) ↦ μ.markedShift x)
      (Λ.prod ν).poissonLaw :=
  isErgodicAddAction_iff_prob.mpr fun _ hs ↦
    poissonLaw_prod_eq_zero_or_one_of_markedShift_invariant hs.1 hs.2

/-- **Strong shift mixing of unmarked Poisson laws**:
`Λ.poissonLaw (A ∩ shift x ⁻¹' B) → Λ.poissonLaw A * Λ.poissonLaw B` along `cocompact E`. -/
theorem tendsto_poissonLaw_inter_preimage_shift {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    {Λ : Measure E} [IsFiniteMeasureOnCompacts Λ] [Λ.IsAddRightInvariant]
    {A B : Set (Measure E)} (hA : MeasurableSet A) (hB : MeasurableSet B) :
    Tendsto (fun x : E ↦ Λ.poissonLaw (A ∩ Measure.shift x ⁻¹' B))
      (cocompact E) (𝓝 (Λ.poissonLaw A * Λ.poissonLaw B)) := by
  let mkUnit : E → E × Unit := fun x ↦ (x, ())
  have hmk : Measurable mkUnit := measurable_id.prodMk measurable_const
  let ι : Measure E → Measure (E × Unit) := fun μ ↦ μ.map mkUnit
  let π : Measure (E × Unit) → Measure E := fun η ↦ η.map Prod.fst
  have hι : Measurable ι := Measure.measurable_map _ hmk
  have hπ : Measurable π := Measure.measurable_map _ measurable_fst
  have hπι (μ : Measure E) : π (ι μ) = μ := by
    simp [ι, π, Measure.map_map measurable_fst hmk, Function.comp_def, mkUnit]
  have hlaw : Λ.poissonLaw.map ι = (Λ.prod (Measure.dirac ())).poissonLaw := by
    have heq : Λ.map mkUnit = Λ.prod (Measure.dirac ()) := by
      ext s hs
      rw [Measure.map_apply hmk hs, Measure.prod_apply hs, ← lintegral_indicator_one (hmk hs)]
      exact lintegral_congr fun x ↦ by
        rw [Measure.dirac_apply' () (measurable_prodMk_left hs)]
        by_cases hx : (x, ()) ∈ s <;> simp [mkUnit, hx]
    simpa only [Measure.map_id] using
      (by simpa only [heq, id_eq] using (isPoissonRandomMeasure_poissonLaw Λ).map hmk :
        IsPoissonRandomMeasure Λ.poissonLaw ι (Λ.prod (Measure.dirac ()))).map_eq_poissonLaw
  have hmeas_eval (S : Set (Measure E)) (hS : MeasurableSet S) :
      (Λ.prod (Measure.dirac ())).poissonLaw (π ⁻¹' S) = Λ.poissonLaw S := by
    rw [← hlaw, Measure.map_apply hι (hπ hS)]; congr 1; ext μ; simp [hπι]
  have hinter (x : E) : (Λ.prod (Measure.dirac ())).poissonLaw
      ((π ⁻¹' A) ∩ Measure.markedShift x ⁻¹' (π ⁻¹' B)) =
        Λ.poissonLaw (A ∩ Measure.shift x ⁻¹' B) := by
    rw [← hlaw, Measure.map_apply hι ((hπ hA).inter ((Measure.measurable_markedShift x) (hπ hB)))]
    congr 1; ext μ; simp only [mem_preimage, mem_inter_iff, hπι]
    rw [show (ι μ).markedShift x = ι (μ.shift x) from by
      dsimp [ι]; rw [Measure.markedShift_def, Measure.shift_def, Measure.map_map
        ((measurable_fst.sub_const x).prodMk measurable_snd) hmk,
        Measure.map_map hmk (measurable_sub_const' x)]; rfl, hπι]
  simpa only [hinter, hmeas_eval A hA, hmeas_eval B hB] using
    tendsto_poissonLaw_prod_inter_preimage_markedShift (Λ := Λ) (ν := Measure.dirac ())
      (hπ hA) (hπ hB)

/-- **Ergodicity of unmarked spatial shift** on `Λ.poissonLaw`. -/
theorem isErgodicAddAction_shift_poissonLaw {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    [Nontrivial E] {Λ : Measure E} [IsFiniteMeasureOnCompacts Λ] [Λ.IsAddRightInvariant] :
    IsErgodicAddAction (fun (x : E) (μ : Measure E) ↦ μ.shift x) Λ.poissonLaw :=
  isErgodicAddAction_iff_prob.mpr fun _ hs ↦
    ergodic_zero_or_one_of_mixing Measure.measurable_shift
      (fun _ _ h1 h2 ↦ tendsto_poissonLaw_inter_preimage_shift h1 h2) hs.1 hs.2

/-! ### Positive and non-ergodic sharpness witnesses on `ℝ` -/

/-- Concrete ergodicity witness on `ℝ`: the unit-rate `ℝ`-marked Poisson law on `ℝ × ℝ` is
ergodic under `Measure.markedShift`. -/
theorem isErgodicAddAction_markedShift_poissonLaw_real :
    IsErgodicAddAction (fun (x : ℝ) (μ : Measure (ℝ × ℝ)) ↦ μ.markedShift x)
      ((volume : Measure ℝ).prod (Measure.dirac (1 : ℝ))).poissonLaw :=
  isErgodicAddAction_markedShift_poissonLaw_prod

/-- Sharpness witness on `ℝ`: the equal mixture of `0` and `volume.prod (dirac 0)` is a stationary
marked probability law that is **not** ergodic under `Measure.markedShift`. -/
theorem not_isErgodicAddAction_markedShift_mixture_real :
    ∃ Q : Measure (Measure (ℝ × ℝ)), IsProbabilityMeasure Q ∧ IsStationaryMarkedMeasureLaw Q ∧
      ¬ IsErgodicAddAction (fun (x : ℝ) (μ : Measure (ℝ × ℝ)) ↦ μ.markedShift x) Q := by
  let μ₀ : Measure (ℝ × ℝ) := 0
  let μ₁ : Measure (ℝ × ℝ) := (volume : Measure ℝ).prod (Measure.dirac (0 : ℝ))
  let Q : Measure (Measure (ℝ × ℝ)) :=
    (1 / 2 : ℝ≥0∞) • Measure.dirac μ₀ + (1 / 2 : ℝ≥0∞) • Measure.dirac μ₁
  have hne : μ₀ ≠ μ₁ := fun h ↦ by
    simpa [μ₀, μ₁, Measure.prod_prod] using congrArg (· (Icc (0 : ℝ) 1 ×ˢ (univ : Set ℝ))) h
  refine ⟨Q, ⟨by simp [Q, ENNReal.inv_two_add_inv_two]⟩, isStationaryMarkedMeasureLaw_iff.mpr
    fun x ↦ ?_, fun herg ↦ ?_⟩
  · have hm := Measure.measurable_markedShift (G := ℝ) (E := ℝ) x
    dsimp only [Q]; rw [Measure.map_add _ _ hm, Measure.map_smul _ hm.aemeasurable,
      Measure.map_smul _ hm.aemeasurable, Measure.map_dirac' hm μ₀, Measure.map_dirac' hm μ₁,
      Measure.markedShift_zero_measure, Measure.markedShift_prod]; dsimp only [μ₀, μ₁]; simp
  · let S : Set (Measure (ℝ × ℝ)) := {μ | μ univ = 0}
    have hmeas : MeasurableSet S :=
      measurableSet_eq_fun (Measure.measurable_coe MeasurableSet.univ) measurable_const
    have hμ₀ : μ₀ ∈ S := by simp [S, μ₀]
    have hμ₁ : μ₁ ∉ S := fun h ↦ hne (Measure.measure_univ_eq_zero.mp h).symm
    have hpre (x : ℝ) : (fun μ : Measure (ℝ × ℝ) ↦ μ.markedShift x) ⁻¹' S = S := by
      ext μ; change (μ.markedShift x) univ = 0 ↔ μ univ = 0
      rw [Measure.markedShift_apply, preimage_univ]
    rcases (isErgodicAddAction_iff.mp herg) hmeas (fun x ↦ by rw [hpre]; simp) with h0 | h1
    · simp [Q, Measure.dirac_apply' _ hmeas, hμ₀, hμ₁] at h0
    · simp [Q, Measure.dirac_apply' _ hmeas.compl, hμ₀, hμ₁] at h1
end ProbabilityTheory
