module

public import PaperLib.Probability.CoveringHittingTimes.MeanHitting
public import PaperLib.Probability.RandomWalk.ElectricalNetwork.Dirichlet
public import Mathlib.Combinatorics.SimpleGraph.Hasse

import PaperLib.Probability.CoveringHittingTimes.TailBounds
import Mathlib.Combinatorics.SimpleGraph.DegreeSum
import TauCeti.Probability.Kernel.Invariance

/-!
# Probabilistic Exit Voltages, Escape Flux, and the Commute-Time Identity

Connects the variational Dirichlet energy of a conductance network `c : V → V → ℝ≥0` to the path
law of `conductanceKernel c`: the exit-before-set probability `x ↦ ℙ_x(τ_A^(0) < τ_B^(0))` attains
`effectiveConductance c A B`, singleton effective conductance equals `vertexConductance c a` times
the escape probability `ℙ_a(τ_B^(0) < τ_{a}^(1))`, and the Chandra–Raghavan–Ruzzo–Smolensky
commute-time identity expresses the commute time between distinct vertices as `totalConductance c *
effectiveResistance c a b` (and `2 * |E| * R_eff(a, b)` on connected finite simple graphs).

The module closes with explicit `Fin 3` witnesses exhibiting strict Rayleigh separation between
`pathGraph 3` (`C_eff = 1/2`, commute time `8`) and `⊤ : SimpleGraph (Fin 3)` (`C_eff = 3/2`,
commute time `4`), as well as failure of symmetry and detailed balance on the directed `3`-cycle.

## Main declarations

- `ProbabilityTheory.effectiveConductance_eq_networkEnergy_exitProb`: attainment of
  `effectiveConductance c A B` by the exit-before-set probability voltage.
- `ProbabilityTheory.effectiveConductance_singleton_eq_mul_escape`: stationary escape-flux
  representation of singleton effective conductance.
- `ProbabilityTheory.effectiveResistance`,
  `ProbabilityTheory.commuteTime_conductanceKernel_ne_top`,
  `ProbabilityTheory.totalConductance_pos_of_meanHittingTime_ne_top`,
  `ProbabilityTheory.effectiveConductance_mul_commuteTime_toReal`,
  `ProbabilityTheory.effectiveConductance_singleton_pos_of_meanHittingTime_ne_top`,
  `ProbabilityTheory.commuteTime_toReal_eq_totalConductance_mul_effectiveResistance`: effective
  resistance and the commute-time identity for conductance networks.
- `SimpleGraph.isIrreducible_randomWalkKernel`, `SimpleGraph.commuteTime_randomWalkKernel_ne_top`,
  `SimpleGraph.commuteTime_randomWalkKernel_toReal`: irreducibility, finiteness, and the
  `2 * |E| * R_eff` commute-time identity for connected finite simple graphs.
- `SimpleGraph.effectiveConductance_pathGraph_three`,
  `SimpleGraph.effectiveConductance_top_fin_three`,
  `SimpleGraph.effectiveConductance_pathGraph_three_lt_top`,
  `SimpleGraph.commuteTime_pathGraph_three_toReal`,
  `SimpleGraph.commuteTime_top_fin_three_toReal`,
  `ProbabilityTheory.exists_not_isConductanceNetwork_fin_three`: `Fin 3` witnesses for strict
  Rayleigh separation, commute-time reduction (`8` to `4`), and failure of symmetry and detailed
  balance on a directed `3`-cycle.

## References

* Ernesto Estrada, Delio Mugnolo, *Hubs-biased resistance distances on graphs and networks*,
  arXiv:2101.07103 (2021) (source licensed under CC BY 4.0).
-/

public section

open MeasureTheory ProbabilityTheory TauCeti.Probability
open scoped ENNReal NNReal

namespace ProbabilityTheory

/-! ### Probabilistic exit voltages, escape flux, and the commute-time identity -/

section PathHelpers

private lemma hittingAfter_zero_eq_one_of_notMem {S : Type*} {A : Set S} {ω : ℕ → S}
    (hω : ω 0 ∉ A) :
    Function.hittingAfter ω A 0 = Function.hittingAfter ω A 1 := by
  apply WithTop.eq_of_forall_le_coe_iff
  intro m
  rw [Function.hittingAfter_le_iff (t := m), Function.hittingAfter_le_iff (t := m)]
  refine ⟨fun ⟨j, ⟨_, hjm⟩, hjA⟩ ↦ ?_, fun ⟨j, ⟨_, hjm⟩, hjA⟩ ↦ ⟨j, ⟨Nat.zero_le j, hjm⟩, hjA⟩⟩
  rcases eq_or_ne j 0 with rfl | hj0
  · exact absurd hjA hω
  · exact ⟨j, ⟨Nat.pos_of_ne_zero hj0, hjm⟩, hjA⟩

private lemma withTop_one_add_lt_one_add {a b : WithTop ℕ} :
    1 + a < 1 + b ↔ a < b := by
  induction a using WithTop.recTopCoe with
  | top => induction b using WithTop.recTopCoe <;> simp
  | coe j =>
    induction b using WithTop.recTopCoe with
    | top => simp
    | coe m =>
      exact WithTop.coe_lt_coe.trans
        ((show 1 + j < 1 + m ↔ j < m by omega).trans WithTop.coe_lt_coe.symm)

variable {V : Type*} [Fintype V] [MeasurableSpace V] [MeasurableSingletonClass V]

private lemma markovChainLaw_shift_one_real (κ : Kernel V V) [IsMarkovKernel κ]
    {E : Set (ℕ → V)} (hEm : MeasurableSet E) (x : V) :
    (markovChainLaw (Measure.dirac x) κ).real ((shift V)^[1] ⁻¹' E) =
      ∑ y : V, (κ x).real {y} * (markovChainLaw (Measure.dirac y) κ).real E := by
  have hP : markovChainLaw (Measure.dirac x) κ ((shift V)^[1] ⁻¹' E) =
      ∑ y : V, κ.markovChainKernel y E * (κ x) {y} := by
    rw [← Measure.map_apply (measurable_shift_iterate 1) hEm,
      Measure.markovChainLaw_map_shift_iterate, pow_one, Measure.dirac_bind κ.measurable,
      Measure.markovChainLaw_eq_comp,
      Measure.bind_apply hEm κ.markovChainKernel.measurable.aemeasurable, lintegral_fintype]
  rw [Measure.real, hP,
    ENNReal.toReal_sum (fun y _ ↦ ENNReal.mul_ne_top (measure_ne_top _ _) (measure_ne_top _ _))]
  refine Finset.sum_congr rfl fun y _ ↦ ?_
  rw [ENNReal.toReal_mul, Kernel.markovChainKernel_apply, mul_comm, Measure.real, Measure.real]

private lemma exit_prob_mem_and_harmonic (κ : Kernel V V) [IsMarkovKernel κ]
    {A B : Set V} (hAB : Disjoint A B) :
    let h : V → ℝ := fun x ↦
      (markovChainLaw (Measure.dirac x) κ).real
        {ω | Function.hittingAfter ω A 0 < Function.hittingAfter ω B 0}
    h ∈ voltageSet A B ∧
      (∀ x, x ∉ A ∪ B → h x = ∑ y : V, (κ x).real {y} * h y) ∧
      (∀ x, markovChainLaw (Measure.dirac x) κ
          {ω | Function.hittingAfter ω (A ∪ B) 0 ≠ ⊤} = 1 →
        h x + (markovChainLaw (Measure.dirac x) κ).real
          {ω | Function.hittingAfter ω B 0 < Function.hittingAfter ω A 0} = 1) := by
  intro h
  have hA : MeasurableSet A := A.to_countable.measurableSet
  have hB : MeasurableSet B := B.to_countable.measurableSet
  have hτA : Measurable (fun ω : ℕ → V ↦ Function.hittingAfter ω A 0) :=
    (Filtration.adapted_piLE.isStoppingTime_hittingAfter (n := 0) hA).measurable'
  have hτB : Measurable (fun ω : ℕ → V ↦ Function.hittingAfter ω B 0) :=
    (Filtration.adapted_piLE.isStoppingTime_hittingAfter (n := 0) hB).measurable'
  set EAB : Set (ℕ → V) :=
    {ω | Function.hittingAfter ω A 0 < Function.hittingAfter ω B 0}
  set EBA : Set (ℕ → V) :=
    {ω | Function.hittingAfter ω B 0 < Function.hittingAfter ω A 0}
  have hEAB : MeasurableSet EAB := measurableSet_lt hτA hτB
  have hEBA : MeasurableSet EBA := measurableSet_lt hτB hτA
  refine ⟨mem_voltageSet_iff.mpr ⟨fun x hxA ↦ ?_, fun x hxB ↦ ?_⟩, fun x hxAB ↦ ?_,
    fun x hhit ↦ ?_⟩
  · have hxB : x ∉ B := Set.disjoint_left.mp hAB hxA
    have hae : ∀ᵐ ω ∂markovChainLaw (Measure.dirac x) κ, ω ∈ EAB := by
      filter_upwards [κ.ae_eval_zero_eq_self x] with ω hω0
      change Function.hittingAfter ω A 0 < Function.hittingAfter ω B 0
      have hA0 : Function.hittingAfter ω A 0 = (0 : WithTop ℕ) :=
        le_bot_iff.mp (Function.hittingAfter_le_of_mem (Nat.zero_le 0) (hω0 ▸ hxA))
      rw [hA0]
      by_contra hle
      have hB0 : Function.hittingAfter ω B 0 = (0 : WithTop ℕ) :=
        le_bot_iff.mp (not_lt.mp hle)
      have hmem : ω 0 ∈ B := by
        have hne : Function.hittingAfter ω B 0 ≠ ⊤ := by simp [hB0]
        simpa [hB0] using Function.hittingAfter_mem_of_ne_top hne
      exact hxB (hω0 ▸ hmem)
    have hprob : markovChainLaw (Measure.dirac x) κ EAB = 1 :=
      (prob_compl_eq_zero_iff hEAB).mp (ae_iff.mp hae)
    change (markovChainLaw (Measure.dirac x) κ).real EAB = 1
    simp [Measure.real, hprob]
  · have hae : ∀ᵐ ω ∂markovChainLaw (Measure.dirac x) κ, ω ∉ EAB := by
      filter_upwards [κ.ae_eval_zero_eq_self x] with ω hω0 hlt
      have hB0 : Function.hittingAfter ω B 0 = (0 : WithTop ℕ) :=
        le_bot_iff.mp (Function.hittingAfter_le_of_mem (Nat.zero_le 0) (hω0 ▸ hxB))
      change Function.hittingAfter ω A 0 < Function.hittingAfter ω B 0 at hlt
      exact not_lt_bot (hB0 ▸ hlt)
    have hnull : markovChainLaw (Measure.dirac x) κ EAB = 0 :=
      (Set.ext fun _ ↦ not_not : {ω : ℕ → V | ¬ ω ∉ EAB} = EAB) ▸ ae_iff.mp hae
    change (markovChainLaw (Measure.dirac x) κ).real EAB = 0
    simp [Measure.real, hnull]
  · have hae : EAB =ᵐ[markovChainLaw (Measure.dirac x) κ] ((shift V)^[1] ⁻¹' EAB) := by
      filter_upwards [κ.ae_eval_zero_eq_self x] with ω hω0
      have hωA : ω 0 ∉ A := fun h1 ↦ hxAB (Or.inl (hω0 ▸ h1))
      have hωB : ω 0 ∉ B := fun h1 ↦ hxAB (Or.inr (hω0 ▸ h1))
      change Function.hittingAfter ω A 0 < Function.hittingAfter ω B 0 ↔
        Function.hittingAfter (shift V ω) A 0 < Function.hittingAfter (shift V ω) B 0
      rw [hittingAfter_zero_eq_one_of_notMem hωA,
        Kernel.hittingAfter_one_eq_one_add_shift, hittingAfter_zero_eq_one_of_notMem hωB,
        Kernel.hittingAfter_one_eq_one_add_shift, withTop_one_add_lt_one_add]
    change (markovChainLaw (Measure.dirac x) κ).real EAB = _
    rw [measureReal_congr hae, markovChainLaw_shift_one_real κ hEAB x]
  · have hunion : EAB ∪ EBA =
        {ω | Function.hittingAfter ω (A ∪ B) 0 ≠ ⊤} := by
      ext ω
      simp only [EAB, EBA, Set.mem_union, Set.mem_ofPred_eq]
      refine ⟨?_, fun hne ↦ ?_⟩
      · rintro (hlt | hlt)
        · exact ne_top_of_le_ne_top (ne_top_of_lt hlt)
            (Function.hittingAfter_set_antitone ω 0 Set.subset_union_left)
        · exact ne_top_of_le_ne_top (ne_top_of_lt hlt)
            (Function.hittingAfter_set_antitone ω 0 Set.subset_union_right)
      · obtain ⟨n, hn⟩ := WithTop.ne_top_iff_exists.mp hne
        have hmem : ω n ∈ A ∪ B := by
          have := Function.hittingAfter_mem_of_ne_top hne; rwa [← hn] at this
        rcases lt_trichotomy (Function.hittingAfter ω A 0)
          (Function.hittingAfter ω B 0) with hlt | heq | hgt
        · exact Or.inl hlt
        · exfalso
          have hleAB : Function.hittingAfter ω B 0 ≤ (n : WithTop ℕ) := by
            rcases hmem with hA' | hB'
            · exact heq ▸ Function.hittingAfter_le_of_mem (Nat.zero_le n) hA'
            · exact Function.hittingAfter_le_of_mem (Nat.zero_le n) hB'
          have hBne : Function.hittingAfter ω B 0 ≠ ⊤ :=
            ne_top_of_le_ne_top WithTop.coe_ne_top hleAB
          obtain ⟨m, hm⟩ := WithTop.ne_top_iff_exists.mp hBne
          have hmB : ω m ∈ B := by
            have := Function.hittingAfter_mem_of_ne_top hBne; rwa [← hm] at this
          have hmA : ω m ∈ A := by
            have := Function.hittingAfter_mem_of_ne_top (heq ▸ hBne)
            rwa [heq, ← hm] at this
          exact Set.disjoint_left.mp hAB hmA hmB
        · exact Or.inr hgt
    have hdisjE : Disjoint EAB EBA := Set.disjoint_left.mpr fun ω h1 h2 ↦ by
      have h1' : Function.hittingAfter ω A 0 < Function.hittingAfter ω B 0 := h1
      have h2' : Function.hittingAfter ω B 0 < Function.hittingAfter ω A 0 := h2
      exact lt_asymm h1' h2'
    change (markovChainLaw (Measure.dirac x) κ).real EAB +
      (markovChainLaw (Measure.dirac x) κ).real EBA = 1
    rw [← measureReal_union hdisjE hEBA, hunion, Measure.real, hhit, ENNReal.toReal_one]

/-- **Dirichlet attainment by the exit-before-set probability.** For a conductance network `c` and
disjoint subsets `A, B ⊆ V`, the exit-before-set voltage `x ↦ ℙ_x(τ_A^(0) < τ_B^(0))` belongs to
`voltageSet A B` and attains `effectiveConductance c A B` as its Dirichlet energy. -/
theorem effectiveConductance_eq_networkEnergy_exitProb {c : V → V → ℝ≥0}
    (hc : IsConductanceNetwork c) {A B : Set V} (hAB : Disjoint A B) :
    (fun x ↦ (markovChainLaw (Measure.dirac x) (conductanceKernel c)).real
        {ω | Function.hittingAfter ω A 0 < Function.hittingAfter ω B 0}) ∈ voltageSet A B ∧
      effectiveConductance c A B =
        networkEnergy c (fun x ↦
          (markovChainLaw (Measure.dirac x) (conductanceKernel c)).real
            {ω | Function.hittingAfter ω A 0 < Function.hittingAfter ω B 0}) := by
  obtain ⟨hmem, hharm, -⟩ := exit_prob_mem_and_harmonic (conductanceKernel c) hAB
  exact ⟨hmem,
    effectiveConductance_eq_networkEnergy_of_harmonic hc hmem fun x hx ↦
      (networkTransitionOp_apply c _ x).trans (hharm x hx).symm⟩

/-- **Probabilistic escape-flux identity.** For a conductance network `c`, a vertex `a ∉ B`, and
almost-sure entrance into `{a} ∪ B` from every vertex, `effectiveConductance c {a} B` equals
`vertexConductance c a` times the escape probability `ℙ_a(τ_B^(0) < τ_{a}^(1))`. -/
theorem effectiveConductance_singleton_eq_mul_escape {c : V → V → ℝ≥0}
    (hc : IsConductanceNetwork c) {a : V} {B : Set V} (haB : a ∉ B)
    (hhit : ∀ x, markovChainLaw (Measure.dirac x) (conductanceKernel c)
      {ω | Function.hittingAfter ω ({a} ∪ B) 0 ≠ ⊤} = 1) :
    effectiveConductance c {a} B =
      vertexConductance c a *
        (markovChainLaw (Measure.dirac a) (conductanceKernel c)).real
          {ω | Function.hittingAfter ω B 0 < Function.hittingAfter ω {a} 1} := by
  classical
  have hAB : Disjoint ({a} : Set V) B := Set.disjoint_singleton_left.mpr haB
  set h : V → ℝ := fun x ↦
    (markovChainLaw (Measure.dirac x) (conductanceKernel c)).real
      {ω | Function.hittingAfter ω {a} 0 < Function.hittingAfter ω B 0}
  set h' : V → ℝ := fun x ↦
    (markovChainLaw (Measure.dirac x) (conductanceKernel c)).real
      {ω | Function.hittingAfter ω B 0 < Function.hittingAfter ω {a} 0}
  obtain ⟨hmem, hharm, hsum1⟩ := exit_prob_mem_and_harmonic (conductanceKernel c) hAB
  have hmem' := mem_voltageSet_iff.mp hmem
  have heff : effectiveConductance c {a} B =
      vertexConductance c a * (1 - networkTransitionOp c h a) := by
    rw [effectiveConductance_eq_networkEnergy_of_harmonic hc hmem
        (fun x hx ↦ (networkTransitionOp_apply c h x).trans (hharm x hx).symm),
      networkEnergy_def, networkDirichlet_eq_sum_vertexConductance_mul hc]
    have hterm : ∀ x : V,
        vertexConductance c x * h x * (h x - networkTransitionOp c h x) =
          if x = a then vertexConductance c a * (1 - networkTransitionOp c h a) else 0 := by
      intro x
      by_cases hxa : x = a
      · subst hxa
        have ha1 : h x = 1 := hmem'.1 x rfl
        rw [ite_eq_left_iff.mpr fun hne ↦ absurd rfl hne, ha1, mul_one]
      · rw [ite_eq_right_iff.mpr fun heq ↦ absurd heq hxa]
        by_cases hxB : x ∈ B
        · have hx0 : h x = 0 := hmem'.2 x hxB; rw [hx0, mul_zero, zero_mul]
        · have hxnot : x ∉ ({a} : Set V) ∪ B := by simp [hxa, hxB]
          have hxh : networkTransitionOp c h x = h x :=
            (networkTransitionOp_apply c h x).trans (hharm x hxnot).symm
          rw [hxh, sub_self, mul_zero]
    rw [Finset.sum_congr rfl fun x _ ↦ hterm x, Finset.sum_ite_eq']
    simp
  have hone_sub : 1 - networkTransitionOp c h a =
      ∑ y : V, (conductanceKernel c a).real {y} * h' y := by
    have hcomp : ∀ y : V, h' y = 1 - h y := fun y ↦ eq_sub_of_add_eq' (hsum1 y (hhit y))
    simp_rw [hcomp]
    have hfun : (fun y : V ↦ 1 - h y) = (fun _ ↦ (1 : ℝ)) - h := rfl
    rw [← networkTransitionOp_apply c (fun y ↦ 1 - h y) a, hfun, networkTransitionOp_sub,
      networkTransitionOp_const]
  have hEBA : MeasurableSet
      {ω : ℕ → V | Function.hittingAfter ω B 0 < Function.hittingAfter ω {a} 0} :=
    measurableSet_lt
      (Filtration.adapted_piLE.isStoppingTime_hittingAfter (n := 0)
        B.to_countable.measurableSet).measurable'
      (Filtration.adapted_piLE.isStoppingTime_hittingAfter (n := 0)
        (measurableSet_singleton a)).measurable'
  have hae :
      ({ω : ℕ → V | Function.hittingAfter ω B 0 <
        Function.hittingAfter ω {a} 1} : Set (ℕ → V)) =ᵐ[
      markovChainLaw (Measure.dirac a) (conductanceKernel c)]
      ((shift V)^[1] ⁻¹'
        {ω | Function.hittingAfter ω B 0 < Function.hittingAfter ω {a} 0}) := by
    filter_upwards [(conductanceKernel c).ae_eval_zero_eq_self a] with ω hω0
    have hωB : ω 0 ∉ B := hω0.symm ▸ haB
    change Function.hittingAfter ω B 0 < Function.hittingAfter ω {a} 1 ↔
      Function.hittingAfter (shift V ω) B 0 < Function.hittingAfter (shift V ω) {a} 0
    rw [hittingAfter_zero_eq_one_of_notMem hωB,
      Kernel.hittingAfter_one_eq_one_add_shift, Kernel.hittingAfter_one_eq_one_add_shift,
      withTop_one_add_lt_one_add]
  rw [heff, hone_sub, ← markovChainLaw_shift_one_real (conductanceKernel c) hEBA a,
    ← measureReal_congr hae]

end PathHelpers

/-! ### Effective resistance and the commute-time identity -/

section CommuteTimeIdentity

/-- The **effective resistance** `R_eff(c; a, b) = C_eff(c; {a}, {b})⁻¹` between `a, b : V`. -/
noncomputable def effectiveResistance {V : Type*} [Fintype V] (c : V → V → ℝ≥0) (a b : V) : ℝ :=
  (effectiveConductance c {a} {b})⁻¹

/-- Definitional expansion of `effectiveResistance`. -/
theorem effectiveResistance_def {V : Type*} [Fintype V] (c : V → V → ℝ≥0) (a b : V) :
    effectiveResistance c a b = (effectiveConductance c {a} {b})⁻¹ := by rfl

/-- Symmetry of effective resistance: `effectiveResistance c a b = effectiveResistance c b a`. -/
theorem effectiveResistance_symm {V : Type*} [Fintype V] (c : V → V → ℝ≥0) (a b : V) :
    effectiveResistance c a b = effectiveResistance c b a := by
  rw [effectiveResistance_def, effectiveResistance_def, effectiveConductance_symm]

variable {V : Type*} [Fintype V] [MeasurableSpace V] [MeasurableSingletonClass V]

/-- If `(conductanceKernel c).meanHittingTime a b ≠ ⊤` and
`(conductanceKernel c).meanHittingTime b a ≠ ⊤`, then the commute time between `a` and `b` is
finite (`≠ ⊤`). -/
theorem commuteTime_conductanceKernel_ne_top {c : V → V → ℝ≥0} {a b : V}
    (hab : (conductanceKernel c).meanHittingTime a b ≠ ⊤)
    (hba : (conductanceKernel c).meanHittingTime b a ≠ ⊤) :
    (conductanceKernel c).commuteTime a b ≠ ⊤ := by
  rw [Kernel.commuteTime_def]
  exact ENNReal.add_ne_top.mpr ⟨hab, hba⟩

private lemma real_poisson_meanHittingTime {c : V → V → ℝ≥0} {u : V}
    (hu : ∀ x, (conductanceKernel c).meanHittingTime x u ≠ ⊤) :
    let g : V → ℝ := fun x ↦ ((conductanceKernel c).meanHittingTime x u).toReal
    g u = 0 ∧ ∀ x ≠ u, g x - networkTransitionOp c g x = 1 := by
  intro g
  refine ⟨by simp [g], fun x hxu ↦ ?_⟩
  have hstep := (conductanceKernel c).meanSetHittingTime_eq_one_add_lintegral
    (measurableSet_singleton u) (Set.mem_singleton_iff.not.mpr hxu)
  rw [← (conductanceKernel c).meanHittingTime_def x u] at hstep
  simp_rw [← (conductanceKernel c).meanHittingTime_def _ u] at hstep
  rw [lintegral_fintype] at hstep
  have hfin_sum : (∑ y : V, (conductanceKernel c).meanHittingTime y u *
      conductanceKernel c x {y}) ≠ ⊤ :=
    ENNReal.sum_ne_top.mpr fun y _ ↦ ENNReal.mul_ne_top (hu y) (measure_ne_top _ _)
  have hreal : g x = 1 + ∑ y : V, (conductanceKernel c x).real {y} * g y := by
    dsimp only [g]
    rw [hstep, ENNReal.toReal_add ENNReal.one_ne_top hfin_sum, ENNReal.toReal_one,
      ENNReal.toReal_sum (fun y _ ↦ ENNReal.mul_ne_top (hu y) (measure_ne_top _ _))]
    refine congrArg (1 + ·) (Finset.sum_congr rfl fun y _ ↦ ?_)
    rw [ENNReal.toReal_mul, mul_comm, Measure.real]
  rw [networkTransitionOp_apply, hreal]; ring

/-- If `a ≠ b` and `(conductanceKernel c).meanHittingTime a b ≠ ⊤`, then
`0 < totalConductance c`. -/
theorem totalConductance_pos_of_meanHittingTime_ne_top {c : V → V → ℝ≥0} {a b : V} (hab : a ≠ b)
    (hfin : (conductanceKernel c).meanHittingTime a b ≠ ⊤) :
    0 < totalConductance c := by
  have hva : 0 < vertexConductance c a := by
    rcases eq_or_lt_of_le (vertexConductance_nonneg c a) with ha0 | hapos
    · exfalso
      have hstep := (conductanceKernel c).meanSetHittingTime_eq_one_add_lintegral
        (measurableSet_singleton b) (Set.mem_singleton_iff.not.mpr hab)
      rw [← (conductanceKernel c).meanHittingTime_def a b,
        conductanceKernel_apply_of_eq_zero ha0.symm,
        lintegral_dirac' a ((conductanceKernel c).measurable_meanSetHittingTime
          (measurableSet_singleton b)),
        ← (conductanceKernel c).meanHittingTime_def a b] at hstep
      exact zero_ne_one ((ENNReal.add_right_inj hfin).mp
        ((add_zero _).trans (hstep.trans (add_comm _ _))))
    · exact hapos
  exact hva.trans_le (vertexConductance_le_totalConductance c a)

/-- **Commute-time product identity (`C_eff * κ = C_tot`).** For a conductance network `c` and
distinct vertices `a ≠ b` whose mean hitting times from every vertex are finite,
`effectiveConductance c {a} {b} * ((conductanceKernel c).commuteTime a b).toReal =
totalConductance c`. -/
theorem effectiveConductance_mul_commuteTime_toReal {c : V → V → ℝ≥0}
    (hc : IsConductanceNetwork c) {a b : V} (hab : a ≠ b)
    (ha : ∀ x, (conductanceKernel c).meanHittingTime x a ≠ ⊤)
    (hb : ∀ x, (conductanceKernel c).meanHittingTime x b ≠ ⊤)
    (hcomm : (conductanceKernel c).commuteTime a b ≠ ⊤ :=
      commuteTime_conductanceKernel_ne_top (hb a) (ha b)) :
    effectiveConductance c {a} {b} * ((conductanceKernel c).commuteTime a b).toReal =
      totalConductance c := by
  set ga : V → ℝ := fun x ↦ ((conductanceKernel c).meanHittingTime x a).toReal
  set gb : V → ℝ := fun x ↦ ((conductanceKernel c).meanHittingTime x b).toReal
  obtain ⟨hga0, hga_step⟩ := real_poisson_meanHittingTime ha
  obtain ⟨hgb0, hgb_step⟩ := real_poisson_meanHittingTime hb
  set κab : ℝ := ((conductanceKernel c).commuteTime a b).toReal
  have hκ_eq : κab = gb a + ga b := by
    dsimp only [κab, ga, gb]; rw [Kernel.commuteTime_def, ENNReal.toReal_add (hb a) (ha b)]
  have hκ_pos : 0 < κab := by
    have h2 : (2 : ℝ) ≤ κab := by
      simpa using ENNReal.toReal_mono hcomm ((conductanceKernel c).two_le_commuteTime_of_ne hab)
    linarith
  set w : V → ℝ := fun x ↦ gb x - ga x + ga b
  set h : V → ℝ := (κab⁻¹ : ℝ) • w
  have hh_mem : h ∈ voltageSet {a} {b} := by
    refine mem_voltageSet_iff.mpr ⟨fun x hx ↦ ?_, fun x hx ↦ ?_⟩
    · rw [Set.mem_singleton_iff.mp hx]
      change κab⁻¹ * (gb a - ga a + ga b) = 1
      have : ga a = 0 := hga0
      rw [this, sub_zero, ← hκ_eq, inv_mul_cancel₀ hκ_pos.ne']
    · rw [Set.mem_singleton_iff.mp hx]
      change κab⁻¹ * (gb b - ga b + ga b) = 0
      have : gb b = 0 := hgb0
      rw [this]; ring
  have hh_mem' := mem_voltageSet_iff.mp hh_mem
  have hw_harm : ∀ x, x ∉ ({a} : Set V) ∪ {b} → networkTransitionOp c w x = w x := fun x hx ↦ by
    have hw_eq : w = (gb - ga) + fun _ ↦ ga b := rfl
    rw [hw_eq, networkTransitionOp_add, networkTransitionOp_sub, networkTransitionOp_const]
    have h1 : gb x - networkTransitionOp c gb x = 1 := hgb_step x fun h1 ↦ hx (Or.inr h1)
    have h2 : ga x - networkTransitionOp c ga x = 1 := hga_step x fun h1 ↦ hx (Or.inl h1)
    change networkTransitionOp c gb x - networkTransitionOp c ga x + ga b = gb x - ga x + ga b
    linarith
  have hh_harm : ∀ x, x ∉ ({a} : Set V) ∪ {b} → networkTransitionOp c h x = h x := fun x hx ↦ by
    dsimp only [h]; rw [networkTransitionOp_smul, hw_harm x hx, Pi.smul_apply, smul_eq_mul]
  have heff : effectiveConductance c {a} {b} = κab⁻¹ * networkDirichlet c h w := by
    rw [effectiveConductance_eq_networkEnergy_of_harmonic hc hh_mem hh_harm, networkEnergy_def,
      networkDirichlet_smul_right]
  have hD_gb : networkDirichlet c h gb = ∑ x : V, vertexConductance c x * h x := by
    rw [networkDirichlet_eq_sum_vertexConductance_mul hc]
    refine Finset.sum_congr rfl fun x _ ↦ ?_
    by_cases hxb : x = b
    · subst hxb; simp [hh_mem'.2 x rfl]
    · rw [hgb_step x hxb, mul_one]
  have hD_ga : networkDirichlet c (fun x ↦ 1 - h x) ga =
      ∑ x : V, vertexConductance c x * (1 - h x) := by
    rw [networkDirichlet_eq_sum_vertexConductance_mul hc]
    refine Finset.sum_congr rfl fun x _ ↦ ?_
    by_cases hxa : x = a
    · subst hxa; simp [hh_mem'.1 x rfl]
    · rw [hga_step x hxa, mul_one]
  have hD_hw : networkDirichlet c h w = totalConductance c := by
    have hw_shift : networkDirichlet c h w = networkDirichlet c h (gb - ga) :=
      networkDirichlet_add_const_right c h (gb - ga) (ga b)
    have h1mh : (fun x : V ↦ 1 - h x) = (fun _ ↦ (1 : ℝ)) - h := rfl
    have hsub_ga : networkDirichlet c (fun x ↦ 1 - h x) ga = -networkDirichlet c h ga := by
      rw [h1mh, networkDirichlet_sub_left, networkDirichlet_const_left, zero_sub]
    calc networkDirichlet c h w
        = networkDirichlet c h gb - networkDirichlet c h ga := by
          rw [hw_shift, networkDirichlet_sub_right]
      _ = (∑ x : V, vertexConductance c x * h x) +
            ∑ x : V, vertexConductance c x * (1 - h x) := by linarith [hsub_ga, hD_gb, hD_ga]
      _ = totalConductance c := by
          rw [← Finset.sum_add_distrib, totalConductance_def]
          exact Finset.sum_congr rfl fun _ _ ↦ by ring
  rw [heff, hD_hw, inv_mul_eq_div, div_mul_cancel₀ _ hκ_pos.ne']

/-- Under finite mean hitting times for `a ≠ b`, `0 < effectiveConductance c {a} {b}`. -/
theorem effectiveConductance_singleton_pos_of_meanHittingTime_ne_top {c : V → V → ℝ≥0}
    (hc : IsConductanceNetwork c) {a b : V} (hab : a ≠ b)
    (ha : ∀ x, (conductanceKernel c).meanHittingTime x a ≠ ⊤)
    (hb : ∀ x, (conductanceKernel c).meanHittingTime x b ≠ ⊤) :
    0 < effectiveConductance c {a} {b} := by
  have hprod := effectiveConductance_mul_commuteTime_toReal hc hab ha hb
  have htot : 0 < totalConductance c := totalConductance_pos_of_meanHittingTime_ne_top hab (hb a)
  rcases eq_or_lt_of_le (effectiveConductance_nonneg c (Set.disjoint_singleton.mpr hab)) with
    h0 | hpos
  · rw [← h0, zero_mul] at hprod; linarith
  · exact hpos

/-- **Chandra–Raghavan–Ruzzo–Smolensky commute-time identity.** For any conductance network `c` on
`V` and distinct vertices `a ≠ b` whose mean hitting times from every vertex are finite, the
commute time equals `totalConductance c * effectiveResistance c a b`. -/
theorem commuteTime_toReal_eq_totalConductance_mul_effectiveResistance {c : V → V → ℝ≥0}
    (hc : IsConductanceNetwork c) {a b : V} (hab : a ≠ b)
    (ha : ∀ x, (conductanceKernel c).meanHittingTime x a ≠ ⊤)
    (hb : ∀ x, (conductanceKernel c).meanHittingTime x b ≠ ⊤)
    (hcomm : (conductanceKernel c).commuteTime a b ≠ ⊤ :=
      commuteTime_conductanceKernel_ne_top (hb a) (ha b)) :
    ((conductanceKernel c).commuteTime a b).toReal =
      totalConductance c * effectiveResistance c a b := by
  have hpos := effectiveConductance_singleton_pos_of_meanHittingTime_ne_top hc hab ha hb
  rw [effectiveResistance_def, ← effectiveConductance_mul_commuteTime_toReal hc hab ha hb hcomm,
    mul_comm (effectiveConductance c {a} {b}), mul_inv_cancel_right₀ hpos.ne']

end CommuteTimeIdentity

end ProbabilityTheory

/-! ### Connected simple-graph specialization and `Fin 3` separation witnesses -/

namespace SimpleGraph

section ConnectedCommuteTime

variable {V : Type*} [Fintype V] [MeasurableSpace V] [MeasurableSingletonClass V]

private lemma reaches_randomWalkKernel_of_adj {G : SimpleGraph V} {x y : V} (h : G.Adj x y) :
    G.randomWalkKernel.Reaches x y := by
  apply Kernel.reaches_of_pos
  have hdeg : 0 < vertexConductance G.unitConductance x := by
    have hle := le_vertexConductance G.unitConductance x y
    rw [unitConductance_of_adj h, NNReal.coe_one] at hle; linarith
  rw [randomWalkKernel_def, conductanceKernel_apply_singleton_of_pos hdeg,
    unitConductance_of_adj h, NNReal.coe_one, ENNReal.ofReal_pos]
  exact div_pos one_pos hdeg

/-- On a connected finite simple graph `G`, `G.randomWalkKernel` is irreducible with respect to
counting measure. -/
theorem isIrreducible_randomWalkKernel {G : SimpleGraph V} (hG : G.Connected) :
    Kernel.IsIrreducible Measure.count G.randomWalkKernel := by
  rw [Kernel.isIrreducible_count_iff_forall_reaches]
  intro x y
  obtain ⟨w⟩ := hG.preconnected x y
  induction w with
  | nil => exact Kernel.Reaches.refl _
  | cons hadj _ ih => exact (reaches_randomWalkKernel_of_adj hadj).trans ih

/-- On a connected finite simple graph `G`, all pairwise commute times of `G.randomWalkKernel` are
finite (`≠ ⊤`). -/
theorem commuteTime_randomWalkKernel_ne_top {G : SimpleGraph V} (hG : G.Connected) (a b : V) :
    G.randomWalkKernel.commuteTime a b ≠ ⊤ := by
  let _ : Kernel.IsIrreducible Measure.count G.randomWalkKernel := isIrreducible_randomWalkKernel hG
  rw [Kernel.commuteTime_def]
  exact ENNReal.add_ne_top.mpr
    ⟨G.randomWalkKernel.meanHittingTime_ne_top_of_isIrreducible a b,
      G.randomWalkKernel.meanHittingTime_ne_top_of_isIrreducible b a⟩

/-- **Commute-time identity for connected finite simple graphs.** If `G : SimpleGraph V` is
connected and `a ≠ b`, then `(G.randomWalkKernel.commuteTime a b).toReal =
2 * (G.edgeSet.ncard : ℝ) * effectiveResistance G.unitConductance a b`. -/
theorem commuteTime_randomWalkKernel_toReal {G : SimpleGraph V} (hG : G.Connected) {a b : V}
    (hab : a ≠ b)
    (hcomm : G.randomWalkKernel.commuteTime a b ≠ ⊤ :=
      commuteTime_randomWalkKernel_ne_top hG a b) :
    (G.randomWalkKernel.commuteTime a b).toReal =
      2 * (G.edgeSet.ncard : ℝ) * effectiveResistance G.unitConductance a b := by
  let _ : Kernel.IsIrreducible Measure.count G.randomWalkKernel := isIrreducible_randomWalkKernel hG
  have hκ : G.randomWalkKernel = conductanceKernel G.unitConductance := randomWalkKernel_def G
  have ha : ∀ x, (conductanceKernel G.unitConductance).meanHittingTime x a ≠ ⊤ := fun x ↦ by
    simpa only [hκ] using G.randomWalkKernel.meanHittingTime_ne_top_of_isIrreducible x a
  have hb : ∀ x, (conductanceKernel G.unitConductance).meanHittingTime x b ≠ ⊤ := fun x ↦ by
    simpa only [hκ] using G.randomWalkKernel.meanHittingTime_ne_top_of_isIrreducible x b
  have hcomm' : (conductanceKernel G.unitConductance).commuteTime a b ≠ ⊤ := by
    simpa only [hκ] using hcomm
  simp only [hκ]
  rw [commuteTime_toReal_eq_totalConductance_mul_effectiveResistance
      (isConductanceNetwork_unitConductance G) hab ha hb hcomm',
    totalConductance_unitConductance]

end ConnectedCommuteTime

section FinThreeWitnesses

private lemma ncard_edgeSet_pathGraph_three :
    (pathGraph 3).edgeSet.ncard = 2 := by
  classical
  rw [← Set.fintypeCard_eq_ncard, card_edgeSet]
  have hsum := sum_degrees_eq_twice_card_edges (pathGraph 3)
  have hdeg0 : (pathGraph 3).degree 0 = 1 := by decide
  have hdeg1 : (pathGraph 3).degree 1 = 2 := by decide
  have hdeg2 : (pathGraph 3).degree 2 = 1 := by decide
  rw [Fin.sum_univ_three, hdeg0, hdeg1, hdeg2] at hsum; omega

private lemma ncard_edgeSet_top_fin_three :
    (⊤ : SimpleGraph (Fin 3)).edgeSet.ncard = 3 := by
  classical
  rw [← Set.fintypeCard_eq_ncard, card_edgeSet, card_edgeFinset_top_eq_card_choose_two]; decide

private lemma effectiveConductance_fin_three_of_deg_one_eq_two (G : SimpleGraph (Fin 3))
    (h01 : G.Adj 0 1) (h12 : G.Adj 1 2) :
    effectiveConductance G.unitConductance {(0 : Fin 3)} {(2 : Fin 3)} =
      1 / 2 + (G.unitConductance 0 2 : ℝ) := by
  let h : Fin 3 → ℝ := ![1, 1 / 2, 0]
  have hh_mem : h ∈ voltageSet {(0 : Fin 3)} {(2 : Fin 3)} :=
    mem_voltageSet_iff.mpr
      ⟨fun x hx ↦ by rw [Set.mem_singleton_iff.mp hx]; rfl,
       fun x hx ↦ by rw [Set.mem_singleton_iff.mp hx]; rfl⟩
  have hv1 : vertexConductance G.unitConductance 1 = 2 := by
    rw [vertexConductance_def, Fin.sum_univ_three, unitConductance_of_adj h01.symm,
      unitConductance_self, unitConductance_of_adj h12]; norm_num
  have hpos1 : 0 < vertexConductance G.unitConductance 1 := by linarith
  have hharm1 : networkTransitionOp G.unitConductance h 1 = h 1 := by
    rw [networkTransitionOp_apply, Fin.sum_univ_three,
      conductanceKernel_real_singleton_of_pos hpos1,
      conductanceKernel_real_singleton_of_pos hpos1,
      conductanceKernel_real_singleton_of_pos hpos1, hv1,
      unitConductance_of_adj h01.symm, unitConductance_self, unitConductance_of_adj h12]
    dsimp only [h]; norm_num
  have hharm : ∀ x : Fin 3, x ∉ ({(0 : Fin 3)} : Set (Fin 3)) ∪ {(2 : Fin 3)} →
      networkTransitionOp G.unitConductance h x = h x := fun x hx ↦ by
    fin_cases x
    · exact absurd (Or.inl rfl) hx
    · exact hharm1
    · exact absurd (Or.inr rfl) hx
  rw [effectiveConductance_eq_networkEnergy_of_harmonic (isConductanceNetwork_unitConductance G)
      hh_mem hharm, networkEnergy_eq_half_sum_sq]
  simp only [Fin.sum_univ_three]
  rw [unitConductance_self, unitConductance_of_adj h01,
    unitConductance_of_adj h01.symm, unitConductance_self, unitConductance_of_adj h12,
    (isConductanceNetwork_unitConductance G).symm 2 0, unitConductance_of_adj h12.symm,
    unitConductance_self]
  have hh0 : h 0 = 1 := rfl
  have hh1 : h 1 = 1 / 2 := rfl
  have hh2 : h 2 = 0 := rfl
  rw [hh0, hh1, hh2]; push_cast; ring

/-- On the `3`-vertex path `pathGraph 3`, the effective conductance between endpoints `0` and `2`
equals `1 / 2`. -/
theorem effectiveConductance_pathGraph_three :
    effectiveConductance (pathGraph 3).unitConductance {(0 : Fin 3)} {(2 : Fin 3)} = 1 / 2 := by
  have h02 : ¬ (pathGraph 3).Adj 0 2 := by decide
  rw [effectiveConductance_fin_three_of_deg_one_eq_two (pathGraph 3) (by decide) (by decide),
    unitConductance_of_not_adj h02]; norm_num

/-- On the complete graph `⊤ : SimpleGraph (Fin 3)`, the effective conductance between `0` and `2`
equals `3 / 2`. -/
theorem effectiveConductance_top_fin_three :
    effectiveConductance (⊤ : SimpleGraph (Fin 3)).unitConductance
      {(0 : Fin 3)} {(2 : Fin 3)} = 3 / 2 := by
  have h02 : (⊤ : SimpleGraph (Fin 3)).Adj 0 2 := by decide
  rw [effectiveConductance_fin_three_of_deg_one_eq_two (⊤ : SimpleGraph (Fin 3))
      (by decide) (by decide), unitConductance_of_adj h02]; norm_num

/-- **Strict Rayleigh monotonicity witness on `Fin 3`.** Adding the direct edge `{0, 2}` to
`pathGraph 3` strictly increases the effective conductance between `0` and `2` from `1 / 2` to
`3 / 2`. -/
theorem effectiveConductance_pathGraph_three_lt_top :
    effectiveConductance (pathGraph 3).unitConductance {(0 : Fin 3)} {(2 : Fin 3)} <
      effectiveConductance (⊤ : SimpleGraph (Fin 3)).unitConductance
        {(0 : Fin 3)} {(2 : Fin 3)} := by
  rw [effectiveConductance_pathGraph_three, effectiveConductance_top_fin_three]; norm_num

/-- On `pathGraph 3`, the commute time between endpoints `0` and `2` equals `8`. -/
theorem commuteTime_pathGraph_three_toReal
    (hcomm : (pathGraph 3).randomWalkKernel.commuteTime 0 2 ≠ ⊤ :=
      commuteTime_randomWalkKernel_ne_top (connected_pathGraph_add_one 2) 0 2) :
    ((pathGraph 3).randomWalkKernel.commuteTime 0 2).toReal = 8 := by
  rw [commuteTime_randomWalkKernel_toReal (connected_pathGraph_add_one 2)
      (by decide : (0 : Fin 3) ≠ 2) hcomm,
    ncard_edgeSet_pathGraph_three, effectiveResistance_def, effectiveConductance_pathGraph_three]
  norm_num

/-- On `⊤ : SimpleGraph (Fin 3)`, the commute time between `0` and `2` drops from `8` to `4`. -/
theorem commuteTime_top_fin_three_toReal
    (hcomm : (⊤ : SimpleGraph (Fin 3)).randomWalkKernel.commuteTime 0 2 ≠ ⊤ :=
      commuteTime_randomWalkKernel_ne_top connected_top 0 2) :
    ((⊤ : SimpleGraph (Fin 3)).randomWalkKernel.commuteTime 0 2).toReal = 4 := by
  rw [commuteTime_randomWalkKernel_toReal connected_top (by decide : (0 : Fin 3) ≠ 2) hcomm,
    ncard_edgeSet_top_fin_three, effectiveResistance_def, effectiveConductance_top_fin_three]
  norm_num

end FinThreeWitnesses

end SimpleGraph

namespace ProbabilityTheory

/-- **Negative witness on `Fin 3`: directed `3`-cycle failing `IsConductanceNetwork` and detailed
balance.** The directed `3`-cycle weight kernel `c(x, x + 1) = 1` (`0` otherwise) on `Fin 3`
violates symmetry (`¬ IsConductanceNetwork c`) and fails detailed balance with respect to
`conductanceMeasure c`. -/
theorem exists_not_isConductanceNetwork_fin_three :
    ∃ c : Fin 3 → Fin 3 → ℝ≥0,
      ¬ IsConductanceNetwork c ∧
      ¬ (conductanceKernel c).IsReversible (conductanceMeasure c) := by
  let c : Fin 3 → Fin 3 → ℝ≥0 := fun x y ↦ if y = x + 1 then 1 else 0
  refine ⟨c, fun hc ↦ ?_, fun hrev ↦ ?_⟩
  · have h01 : (1 : ℝ≥0) = 0 := by simpa [c] using hc.symm 0 1
    exact one_ne_zero h01
  · have h01 := (Kernel.isReversible_iff_singleton.mp hrev) 0 1
    have hv0 : vertexConductance c 0 = 1 := by
      rw [vertexConductance_def, Fin.sum_univ_three]; dsimp only [c]; norm_num
    have hv1 : vertexConductance c 1 = 1 := by
      rw [vertexConductance_def, Fin.sum_univ_three]; dsimp only [c]; norm_num
    have hpos0 : 0 < vertexConductance c 0 := by linarith
    have hpos1 : 0 < vertexConductance c 1 := by linarith
    rw [conductanceMeasure_singleton, conductanceMeasure_singleton,
      conductanceKernel_apply_singleton_of_pos hpos0,
      conductanceKernel_apply_singleton_of_pos hpos1, hv0, hv1] at h01
    have hc01 : (c 0 1 : ℝ) = 1 := by dsimp only [c]; norm_num
    have hc10 : (c 1 0 : ℝ) = 0 := by dsimp only [c]; norm_num
    rw [hc01, hc10] at h01; norm_num at h01

end ProbabilityTheory

end
