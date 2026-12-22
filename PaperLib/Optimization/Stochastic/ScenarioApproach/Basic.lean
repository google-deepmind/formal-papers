module

public import PaperLib.Optimization.ChanceConstrained.Basic
public import Mathlib.MeasureTheory.Constructions.Pi

/-!
# Scenario Programs, Violation Probability, Support Scenarios, and Lagrangian Dual Filtering

Foundational infrastructure for scenario optimization over an arbitrary decision space `X` and
uncertainty space `Ξ`:

1. **Scenario feasible sets (`PaperLib.Optimization.scenarioFeasibleSet`)**: finite-sample
   intersections `X₀ ∩ ⋂ i ∈ s, Xset (ω i)`, index-set antitonicity, single-scenario removal
   supersets, preservation of convexity, closedness, and compactness (without Hausdorff
   separation), and exact equivalence with zero-risk sample-based joint chance constraints
   (`ChanceConstrained.IsSampleJCCFeasible` at `ε = 0` for `1 ≤ n`).
2. **Scenario violation probability (`PaperLib.Optimization.scenarioViolationProb`)**: real-valued
   violation mass `P.real {ξ | x ∉ Xset ξ}`, probability-measure bounds and complementation `1 -
   P.real {ξ | x ∈ Xset ξ}`, exact equivalence with measure-theoretic joint chance constraints
   (`ChanceConstrained.IsMeasureJCCFeasible`), and Tonelli Borel measurability on `σ`-finite spaces
   (`PaperLib.Optimization.measurable_scenarioViolationProb`).
3. **Support scenarios, sample complexity, and Helly dimension**: strict-improvement support
   scenarios (`PaperLib.Optimization.IsSupportScenario`,
   `PaperLib.Optimization.supportScenarioFinset`), optimal-value and unique-minimizer
   characterizations (`PaperLib.Optimization.isSupportScenario_iff_sInf_lt`,
   `PaperLib.Optimization.IsUniqueMinOn`,
   `PaperLib.Optimization.isSupportScenario_iff_ne_of_isUniqueMin`), empirical sample complexity
   (`PaperLib.Optimization.sampleComplexity`), and almost-sure Helly bounds and Helly dimension
   (`PaperLib.Optimization.IsHellyBound`, `PaperLib.Optimization.hellyDimension`).
4. **Lagrangian KKT saddle-point dual filter (`PaperLib.Optimization.IsScenarioKKTSaddle`)**: vector
   inequality scenario sets (`PaperLib.Optimization.ineqScenarioSet`), active dual multiplier
   scenarios (`PaperLib.Optimization.activeDualScenarios`), reduced dual support-search sets
   (`PaperLib.Optimization.dualSupportSearch`), global optimality of `xStar` on active dual
   scenarios, inclusion `supportScenarioFinset ⊆ dualSupportSearch ⊆ activeDualScenarios`,
   exactness under inactive non-obstruction, and a concrete one-dimensional benchmark on `Set.Icc
   (0 : ℝ) 10`.

## Main declarations

- `PaperLib.Optimization.scenarioFeasibleSet`, `PaperLib.Optimization.scenarioViolationProb`,
  `PaperLib.Optimization.measurable_scenarioViolationProb`.
- `PaperLib.Optimization.IsSupportScenario`, `PaperLib.Optimization.supportScenarioFinset`,
  `PaperLib.Optimization.IsUniqueMinOn`, `PaperLib.Optimization.isSupportScenario_iff_sInf_lt`,
  `PaperLib.Optimization.isSupportScenario_iff_ne_of_isUniqueMin`,
  `PaperLib.Optimization.sampleComplexity`, `PaperLib.Optimization.IsHellyBound`,
  `PaperLib.Optimization.hellyDimension`.
- `PaperLib.Optimization.ineqScenarioSet`, `PaperLib.Optimization.IsScenarioKKTSaddle`,
  `PaperLib.Optimization.activeDualScenarios`, `PaperLib.Optimization.dualSupportSearch`,
  `PaperLib.Optimization.IsScenarioKKTSaddle.le_on_activeDualScenarios`,
  `PaperLib.Optimization.IsScenarioKKTSaddle.supportScenarioFinset_subset_dualSupportSearch`,
  `PaperLib.Optimization.IsScenarioKKTSaddle.dualSupportSearch_eq_supportScenarioFinset`.

## References

* Qian Zhang, Apurv Shukla, Le Xie, *Efficient Scenario Generation for Chance-constrained
  Economic Dispatch Considering Ambient Wind Conditions*, arXiv:2311.02250 (2023) (source
  licensed under CC BY 4.0).
-/

public section

open MeasureTheory Set

namespace PaperLib.Optimization

/-! ### Scenario feasible sets and empirical joint chance-constraint bridge -/

section ScenarioFeasibleSet
variable {X Ξ : Type*}

/-- Finite-sample scenario feasible set `X₀ ∩ ⋂ i ∈ s, Xset (ω i)` associated with base domain
`X₀`, scenario constraint family `Xset`, finite index set `s`, and scenario map `ω`. -/
def scenarioFeasibleSet (X₀ : Set X) (Xset : Ξ → Set X) {ι : Type*} (s : Finset ι)
    (ω : ι → Ξ) : Set X :=
  X₀ ∩ ⋂ i ∈ s, Xset (ω i)

/-- Unfolded definition of `PaperLib.Optimization.scenarioFeasibleSet`. -/
theorem scenarioFeasibleSet_def (X₀ : Set X) (Xset : Ξ → Set X) {ι : Type*} (s : Finset ι)
    (ω : ι → Ξ) :
    scenarioFeasibleSet X₀ Xset s ω = X₀ ∩ ⋂ i ∈ s, Xset (ω i) := by
  rfl

@[grind =]
theorem mem_scenarioFeasibleSet_iff {X₀ : Set X} {Xset : Ξ → Set X} {ι : Type*} {s : Finset ι}
    {ω : ι → Ξ} {x : X} :
    x ∈ scenarioFeasibleSet X₀ Xset s ω ↔ x ∈ X₀ ∧ ∀ i ∈ s, x ∈ Xset (ω i) := by
  simp [scenarioFeasibleSet_def]

@[simp]
theorem scenarioFeasibleSet_empty (X₀ : Set X) (Xset : Ξ → Set X) {ι : Type*} (ω : ι → Ξ) :
    scenarioFeasibleSet X₀ Xset (∅ : Finset ι) ω = X₀ := by
  ext x; simp [mem_scenarioFeasibleSet_iff]

@[simp]
theorem scenarioFeasibleSet_singleton (X₀ : Set X) (Xset : Ξ → Set X) {ι : Type*} (i : ι)
    (ω : ι → Ξ) :
    scenarioFeasibleSet X₀ Xset ({i} : Finset ι) ω = X₀ ∩ Xset (ω i) := by
  ext x; simp [mem_scenarioFeasibleSet_iff]

/-- Adjoining scenario `i` intersects `scenarioFeasibleSet` with `Xset (ω i)`. -/
theorem scenarioFeasibleSet_insert {ι : Type*} [DecidableEq ι] (X₀ : Set X) (Xset : Ξ → Set X)
    (i : ι) (s : Finset ι) (ω : ι → Ξ) :
    scenarioFeasibleSet X₀ Xset (insert i s) ω = scenarioFeasibleSet X₀ Xset s ω ∩ Xset (ω i) := by
  ext x
  simp only [mem_scenarioFeasibleSet_iff, Finset.mem_insert, mem_inter_iff, forall_eq_or_imp]
  tauto

/-- Scenario feasible set of a union `s₁ ∪ s₂` as the intersection of the constituent feasible
sets (assuming `X₀` on both sides). -/
theorem scenarioFeasibleSet_union {ι : Type*} [DecidableEq ι] (X₀ : Set X) (Xset : Ξ → Set X)
    (s₁ s₂ : Finset ι) (ω : ι → Ξ) :
    scenarioFeasibleSet X₀ Xset (s₁ ∪ s₂) ω =
      scenarioFeasibleSet X₀ Xset s₁ ω ∩ scenarioFeasibleSet X₀ Xset s₂ ω := by
  ext x
  simp only [mem_scenarioFeasibleSet_iff, Finset.mem_union, mem_inter_iff]
  constructor
  · rintro ⟨hx₀, h⟩
    exact ⟨⟨hx₀, fun i hi ↦ h i (Or.inl hi)⟩, ⟨hx₀, fun i hi ↦ h i (Or.inr hi)⟩⟩
  · rintro ⟨⟨hx₀, h₁⟩, ⟨_, h₂⟩⟩
    exact ⟨hx₀, fun i hi ↦ hi.elim (h₁ i) (h₂ i)⟩

/-- Antitonicity of `scenarioFeasibleSet` in the finite scenario index set `s`. -/
theorem scenarioFeasibleSet_anti {X₀ : Set X} {Xset : Ξ → Set X} {ι : Type*} {s₁ s₂ : Finset ι}
    {ω : ι → Ξ} (h : s₁ ⊆ s₂) :
    scenarioFeasibleSet X₀ Xset s₂ ω ⊆ scenarioFeasibleSet X₀ Xset s₁ ω := fun _ hx ↦ by
  simp only [mem_scenarioFeasibleSet_iff] at hx ⊢
  exact ⟨hx.1, fun i hi ↦ hx.2 i (h hi)⟩

/-- Removing scenario `i` enlarges `scenarioFeasibleSet`. -/
theorem scenarioFeasibleSet_erase_superset {ι : Type*} [DecidableEq ι] (X₀ : Set X)
    (Xset : Ξ → Set X) (s : Finset ι) (ω : ι → Ξ) (i : ι) :
    scenarioFeasibleSet X₀ Xset s ω ⊆ scenarioFeasibleSet X₀ Xset (s.erase i) ω :=
  scenarioFeasibleSet_anti (Finset.erase_subset i s)

/-- Convexity of `scenarioFeasibleSet` when `X₀` and each sampled `Xset (ω i)` are convex. -/
theorem convex_scenarioFeasibleSet [AddCommMonoid X] [Module ℝ X] {X₀ : Set X} {Xset : Ξ → Set X}
    {ι : Type*} {s : Finset ι} {ω : ι → Ξ} (hX₀ : Convex ℝ X₀)
    (hXset : ∀ i ∈ s, Convex ℝ (Xset (ω i))) :
    Convex ℝ (scenarioFeasibleSet X₀ Xset s ω) :=
  hX₀.inter (convex_iInter₂ hXset)

/-- Closedness of `scenarioFeasibleSet` when `X₀` and each sampled `Xset (ω i)` are closed. -/
theorem isClosed_scenarioFeasibleSet [TopologicalSpace X] {X₀ : Set X} {Xset : Ξ → Set X}
    {ι : Type*} {s : Finset ι} {ω : ι → Ξ} (hX₀ : IsClosed X₀)
    (hXset : ∀ i ∈ s, IsClosed (Xset (ω i))) :
    IsClosed (scenarioFeasibleSet X₀ Xset s ω) :=
  hX₀.inter (isClosed_biInter hXset)

/-- Compactness of `scenarioFeasibleSet` when `X₀` is compact and each sampled `Xset (ω i)` is
closed (requiring no Hausdorff separation on `X`). -/
theorem isCompact_scenarioFeasibleSet [TopologicalSpace X] {X₀ : Set X} {Xset : Ξ → Set X}
    {ι : Type*} {s : Finset ι} {ω : ι → Ξ} (hX₀ : IsCompact X₀)
    (hXset : ∀ i ∈ s, IsClosed (Xset (ω i))) :
    IsCompact (scenarioFeasibleSet X₀ Xset s ω) :=
  hX₀.inter_right (isClosed_biInter hXset)

/-- Bridge to sample-based joint chance constraints: for `1 ≤ n`, full-sample scenario feasibility
on `Fin n` under `ξ ↦ {x | ChanceConstrained.JointSatisfied g x ξ}` is equivalent to `x ∈ X₀` and
`ChanceConstrained.IsSampleJCCFeasible g ω 0 x`. -/
theorem mem_scenarioFeasibleSet_univ_iff_isSampleJCCFeasible {m n : ℕ} {X₀ : Set X}
    {g : Fin m → X → Ξ → ℝ} {ω : Fin n → Ξ} {x : X} (hn : 1 ≤ n) :
    x ∈ scenarioFeasibleSet X₀ (fun ξ ↦ {y | ChanceConstrained.JointSatisfied g y ξ})
        Finset.univ ω ↔
      x ∈ X₀ ∧ ChanceConstrained.IsSampleJCCFeasible g ω 0 x := by
  have hn0 : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.pos_iff_ne_zero.mp hn)
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  simp only [mem_scenarioFeasibleSet_iff, Finset.mem_univ, Set.mem_ofPred_eq, forall_true_left,
    ChanceConstrained.isSampleJCCFeasible_iff, ChanceConstrained.sampleJCCRate_def, sub_zero]
  refine and_congr_right fun _ ↦ ⟨fun hall ↦ ?_, fun hrate i ↦ ?_⟩
  · have hsum : ∑ i : Fin n, (ChanceConstrained.jointSatisfiedEvent g x).indicator (1 : Ξ → ℝ)
        (ω i) = n := by
      calc ∑ i : Fin n, (ChanceConstrained.jointSatisfiedEvent g x).indicator (1 : Ξ → ℝ) (ω i)
          = ∑ _i : Fin n, (1 : ℝ) := Finset.sum_congr rfl fun i _ ↦ by
              simp [ChanceConstrained.mem_jointSatisfiedEvent_iff.mpr (hall i)]
        _ = n := by simp
    rw [hsum, inv_mul_cancel₀ hn0]
  · by_contra hni
    have hle_sum : ∑ j : Fin n, (ChanceConstrained.jointSatisfiedEvent g x).indicator (1 : Ξ → ℝ)
        (ω j) ≤ (n : ℝ) - 1 := by
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i)]
      have hi0 : (ChanceConstrained.jointSatisfiedEvent g x).indicator (1 : Ξ → ℝ) (ω i) = 0 :=
        Set.indicator_of_notMem (ChanceConstrained.mem_jointSatisfiedEvent_iff.not.mpr hni) _
      have hrest : ∑ j ∈ Finset.univ.erase i,
          (ChanceConstrained.jointSatisfiedEvent g x).indicator (1 : Ξ → ℝ) (ω j) ≤
            ((Finset.univ.erase i).card : ℝ) := by
        calc ∑ j ∈ Finset.univ.erase i,
            (ChanceConstrained.jointSatisfiedEvent g x).indicator (1 : Ξ → ℝ) (ω j)
            ≤ ∑ _j ∈ Finset.univ.erase i, (1 : ℝ) := Finset.sum_le_sum fun j _ ↦ by
                by_cases hj : ω j ∈ ChanceConstrained.jointSatisfiedEvent g x <;> simp [hj]
          _ = ((Finset.univ.erase i).card : ℝ) := by simp
      have hcard : ((Finset.univ.erase i).card : ℝ) = (n : ℝ) - 1 := by
        rw [Finset.card_erase_of_mem (Finset.mem_univ i), Finset.card_fin, Nat.cast_sub hn,
          Nat.cast_one]
      linarith
    have hlt : (n : ℝ)⁻¹ * ∑ j : Fin n,
        (ChanceConstrained.jointSatisfiedEvent g x).indicator (1 : Ξ → ℝ) (ω j) < 1 := by
      calc (n : ℝ)⁻¹ * ∑ j : Fin n,
          (ChanceConstrained.jointSatisfiedEvent g x).indicator (1 : Ξ → ℝ) (ω j)
          ≤ (n : ℝ)⁻¹ * ((n : ℝ) - 1) :=
            mul_le_mul_of_nonneg_left hle_sum (inv_nonneg.mpr hn_pos.le)
        _ < (n : ℝ)⁻¹ * n :=
            mul_lt_mul_of_pos_left (by linarith) (inv_pos.mpr hn_pos)
        _ = 1 := inv_mul_cancel₀ hn0
    linarith

end ScenarioFeasibleSet

/-! ### Scenario violation probability, JCC bridge, and Tonelli Borel measurability -/

section ScenarioViolationProb
variable {X Ξ : Type*} [MeasurableSpace Ξ]

/-- Scenario violation probability `P.real {ξ | x ∉ Xset ξ}` of decision `x` under measure `P`. -/
noncomputable def scenarioViolationProb (P : Measure Ξ) (Xset : Ξ → Set X) (x : X) : ℝ :=
  P.real {ξ | x ∉ Xset ξ}

/-- Unfolded definition of `PaperLib.Optimization.scenarioViolationProb`. -/
theorem scenarioViolationProb_def (P : Measure Ξ) (Xset : Ξ → Set X) (x : X) :
    scenarioViolationProb P Xset x = P.real {ξ | x ∉ Xset ξ} := by
  rfl

@[simp]
theorem scenarioViolationProb_zero (Xset : Ξ → Set X) (x : X) :
    scenarioViolationProb (0 : Measure Ξ) Xset x = 0 := by
  simp [scenarioViolationProb_def]

/-- Nonnegativity of `scenarioViolationProb`. -/
theorem scenarioViolationProb_nonneg (P : Measure Ξ) (Xset : Ξ → Set X) (x : X) :
    0 ≤ scenarioViolationProb P Xset x :=
  measureReal_nonneg

/-- For a probability measure `P`, `scenarioViolationProb P Xset x ≤ 1`. -/
theorem scenarioViolationProb_le_one (P : Measure Ξ) [IsProbabilityMeasure P] (Xset : Ξ → Set X)
    (x : X) :
    scenarioViolationProb P Xset x ≤ 1 :=
  (measureReal_mono (subset_univ _)).trans_eq (by simp [Measure.real])

/-- Complementation identity `scenarioViolationProb P Xset x = 1 - P.real {ξ | x ∈ Xset ξ}` for a
probability measure `P` when `{ξ | x ∈ Xset ξ}` is measurable. -/
theorem scenarioViolationProb_eq_one_sub (P : Measure Ξ) [IsProbabilityMeasure P]
    {Xset : Ξ → Set X} {x : X} (hm : MeasurableSet {ξ | x ∈ Xset ξ}) :
    scenarioViolationProb P Xset x = 1 - P.real {ξ | x ∈ Xset ξ} := by
  have huniv : P.real univ = 1 := by simp [Measure.real]
  have hcompl : {ξ | x ∉ Xset ξ} = {ξ | x ∈ Xset ξ}ᶜ := rfl
  rw [scenarioViolationProb_def, hcompl, measureReal_compl hm, huniv]

/-- Equivalence `scenarioViolationProb P Xset x ≤ ε ↔ 1 - ε ≤ P.real {ξ | x ∈ Xset ξ}` for a
probability measure `P` and measurable satisfaction event `{ξ | x ∈ Xset ξ}`. -/
theorem scenarioViolationProb_le_iff (P : Measure Ξ) [IsProbabilityMeasure P] {Xset : Ξ → Set X}
    {x : X} {ε : ℝ} (hm : MeasurableSet {ξ | x ∈ Xset ξ}) :
    scenarioViolationProb P Xset x ≤ ε ↔ 1 - ε ≤ P.real {ξ | x ∈ Xset ξ} := by
  rw [scenarioViolationProb_eq_one_sub P hm]
  constructor <;> intro h <;> linarith

/-- Bridge connecting `scenarioViolationProb P ... x ≤ ε` to measure-theoretic joint chance
constraints `ChanceConstrained.IsMeasureJCCFeasible P g ε x`. -/
theorem scenarioViolationProb_le_iff_isMeasureJCCFeasible (P : Measure Ξ) [IsProbabilityMeasure P]
    {m : ℕ} {g : Fin m → X → Ξ → ℝ} {ε : ℝ} {x : X}
    (hm : MeasurableSet (ChanceConstrained.jointSatisfiedEvent g x)) :
    scenarioViolationProb P (fun ξ ↦ {y | ChanceConstrained.JointSatisfied g y ξ}) x ≤ ε ↔
      ChanceConstrained.IsMeasureJCCFeasible P g ε x :=
  scenarioViolationProb_le_iff P hm

/-- Tonelli Borel measurability of `x ↦ scenarioViolationProb P Xset x` for any `σ`-finite measure
`P` when the feasibility graph `{p : X × Ξ | p.1 ∈ Xset p.2}` is product-measurable. -/
theorem measurable_scenarioViolationProb [MeasurableSpace X] (P : Measure Ξ) [SigmaFinite P]
    {Xset : Ξ → Set X} (hXset : MeasurableSet {p : X × Ξ | p.1 ∈ Xset p.2}) :
    Measurable (scenarioViolationProb P Xset) :=
  (measurable_measure_prodMk_left hXset.compl).ennreal_toReal

end ScenarioViolationProb

/-! ### Support scenarios, unique minimizers, sample complexity, and Helly dimension -/

section SupportAndHelly
variable {X Ξ : Type*}

/-- Point `xStar` is the unique minimizer of `c` on `S`: `xStar ∈ S` and `c xStar < c y` for every
`y ∈ S` distinct from `xStar`. -/
def IsUniqueMinOn (c : X → ℝ) (S : Set X) (xStar : X) : Prop :=
  xStar ∈ S ∧ ∀ y ∈ S, y ≠ xStar → c xStar < c y

/-- Unfolded definition of `PaperLib.Optimization.IsUniqueMinOn`. -/
theorem isUniqueMinOn_def (c : X → ℝ) (S : Set X) (xStar : X) :
    IsUniqueMinOn c S xStar ↔ xStar ∈ S ∧ ∀ y ∈ S, y ≠ xStar → c xStar < c y := by
  exact Iff.rfl

@[grind =]
theorem isUniqueMinOn_iff {c : X → ℝ} {S : Set X} {xStar : X} :
    IsUniqueMinOn c S xStar ↔ xStar ∈ S ∧ ∀ y ∈ S, y ≠ xStar → c xStar < c y := by
  exact Iff.rfl

/-- Membership of `xStar` in `S` from `IsUniqueMinOn c S xStar`. -/
theorem IsUniqueMinOn.mem {c : X → ℝ} {S : Set X} {xStar : X} (h : IsUniqueMinOn c S xStar) :
    xStar ∈ S :=
  h.1

/-- Strict objective inequality `c xStar < c y` for `y ∈ S` with `y ≠ xStar`. -/
theorem IsUniqueMinOn.lt_of_ne {c : X → ℝ} {S : Set X} {xStar y : X}
    (h : IsUniqueMinOn c S xStar) (hy : y ∈ S) (hne : y ≠ xStar) :
    c xStar < c y :=
  h.2 y hy hne

/-- Non-strict optimality `c xStar ≤ c y` for all `y ∈ S` from `IsUniqueMinOn`. -/
theorem IsUniqueMinOn.le {c : X → ℝ} {S : Set X} {xStar y : X} (h : IsUniqueMinOn c S xStar)
    (hy : y ∈ S) :
    c xStar ≤ c y := by
  by_cases hne : y = xStar
  · rw [hne]
  · exact (h.lt_of_ne hy hne).le

/-- `IsUniqueMinOn c S xStar` implies `IsMinOn c S xStar`. -/
theorem IsUniqueMinOn.isMinOn {c : X → ℝ} {S : Set X} {xStar : X} (h : IsUniqueMinOn c S xStar) :
    IsMinOn c S xStar :=
  fun _ hy ↦ h.le hy

/-- Under `IsUniqueMinOn c S xStar`, any `y ∈ S` with `c y ≤ c xStar` equals `xStar`. -/
theorem IsUniqueMinOn.eq_of_le {c : X → ℝ} {S : Set X} {xStar y : X}
    (h : IsUniqueMinOn c S xStar) (hy : y ∈ S) (hle : c y ≤ c xStar) :
    y = xStar := by
  by_contra hne
  exact (h.lt_of_ne hy hne).not_ge hle

/-- Characterization of `IsUniqueMinOn` via `IsMinOn` and uniqueness of attainment. -/
theorem isUniqueMinOn_iff_isMinOn_and_eq {c : X → ℝ} {S : Set X} {xStar : X} :
    IsUniqueMinOn c S xStar ↔
      xStar ∈ S ∧ IsMinOn c S xStar ∧ ∀ y ∈ S, c y ≤ c xStar → y = xStar :=
  ⟨fun h ↦ ⟨h.mem, h.isMinOn, fun _ hy hle ↦ h.eq_of_le hy hle⟩,
    fun ⟨hx, hmin, heq⟩ ↦ ⟨hx, fun y hy hne ↦
      lt_of_le_of_ne (hmin hy) fun hc ↦ hne (heq y hy hc.symm.le)⟩⟩

/-- If `xStar ∈ S` satisfies `IsMinOn c S xStar`, then `sInf (c '' S) = c xStar`. -/
theorem IsUniqueMinOn.csInf_eq {c : X → ℝ} {S : Set X} {xStar : X} (h : IsUniqueMinOn c S xStar) :
    sInf (c '' S) = c xStar :=
  IsLeast.csInf_eq ⟨mem_image_of_mem c h.mem, by rintro _ ⟨y, hy, rfl⟩; exact h.le hy⟩

/-- Under strict convexity of `c` on `S`, any minimizer `xStar ∈ S` of `c` on `S` is the unique
minimizer (`IsUniqueMinOn c S xStar`). -/
theorem StrictConvexOn.isUniqueMinOn_of_isMinOn [AddCommMonoid X] [Module ℝ X] {S : Set X}
    {c : X → ℝ} (hsc : StrictConvexOn ℝ S c) {xStar : X} (hx : xStar ∈ S)
    (hmin : IsMinOn c S xStar) :
    IsUniqueMinOn c S xStar := by
  refine ⟨hx, fun y hy hne ↦ ?_⟩
  by_contra hge
  have _hle : c y ≤ c xStar := not_lt.mp hge
  have hmid_mem : (1 / 2 : ℝ) • xStar + (1 / 2 : ℝ) • y ∈ S :=
    hsc.1 hx hy (by norm_num) (by norm_num) (by norm_num)
  have hmid_lt : c ((1 / 2 : ℝ) • xStar + (1 / 2 : ℝ) • y) <
      (1 / 2 : ℝ) * c xStar + (1 / 2 : ℝ) * c y :=
    hsc.2 hx hy hne.symm (by norm_num) (by norm_num) (by norm_num)
  have hmid_ge : c xStar ≤ c ((1 / 2 : ℝ) • xStar + (1 / 2 : ℝ) • y) := hmin hmid_mem
  linarith

/-- Strict-improvement support scenario: `i ∈ s` and there exists a point feasible for `s.erase i`
whose objective value is strictly below `sInf (c '' scenarioFeasibleSet X₀ Xset s ω)`. -/
def IsSupportScenario (X₀ : Set X) (Xset : Ξ → Set X) (c : X → ℝ) {ι : Type*} (s : Finset ι)
    (ω : ι → Ξ) (i : ι) : Prop := by
  classical
  exact i ∈ s ∧ ∃ x ∈ scenarioFeasibleSet X₀ Xset (s.erase i) ω,
    c x < sInf (c '' scenarioFeasibleSet X₀ Xset s ω)

/-- Explicit formula for `PaperLib.Optimization.IsSupportScenario` under `[DecidableEq ι]`. -/
theorem isSupportScenario_def {ι : Type*} [DecidableEq ι] (X₀ : Set X) (Xset : Ξ → Set X)
    (c : X → ℝ) (s : Finset ι) (ω : ι → Ξ) (i : ι) :
    IsSupportScenario X₀ Xset c s ω i ↔
      i ∈ s ∧ ∃ x ∈ scenarioFeasibleSet X₀ Xset (s.erase i) ω,
        c x < sInf (c '' scenarioFeasibleSet X₀ Xset s ω) := by
  dsimp only [IsSupportScenario]
  obtain rfl : Classical.decEq ι = ‹DecidableEq ι› := Subsingleton.elim _ _
  rfl

@[grind =]
theorem isSupportScenario_iff {ι : Type*} [DecidableEq ι] {X₀ : Set X} {Xset : Ξ → Set X}
    {c : X → ℝ} {s : Finset ι} {ω : ι → Ξ} {i : ι} :
    IsSupportScenario X₀ Xset c s ω i ↔
      i ∈ s ∧ ∃ x ∈ scenarioFeasibleSet X₀ Xset (s.erase i) ω,
        c x < sInf (c '' scenarioFeasibleSet X₀ Xset s ω) :=
  isSupportScenario_def X₀ Xset c s ω i

/-- Any support scenario `i` belongs to `s`. -/
theorem IsSupportScenario.mem {X₀ : Set X} {Xset : Ξ → Set X} {c : X → ℝ} {ι : Type*}
    {s : Finset ι} {ω : ι → Ξ} {i : ι} (h : IsSupportScenario X₀ Xset c s ω i) :
    i ∈ s := by
  classical
  exact (isSupportScenario_iff.mp h).1

/-- `DecidableEq`-free characterization of `IsSupportScenario`. -/
theorem isSupportScenario_iff_forall_ne {X₀ : Set X} {Xset : Ξ → Set X} {c : X → ℝ} {ι : Type*}
    {s : Finset ι} {ω : ι → Ξ} {i : ι} :
    IsSupportScenario X₀ Xset c s ω i ↔
      i ∈ s ∧ ∃ x ∈ X₀, (∀ j ∈ s, j ≠ i → x ∈ Xset (ω j)) ∧
        c x < sInf (c '' scenarioFeasibleSet X₀ Xset s ω) := by
  classical
  simp only [isSupportScenario_iff, mem_scenarioFeasibleSet_iff, Finset.mem_erase]
  exact and_congr_right fun _ ↦ ⟨fun ⟨x, ⟨hx₀, hx⟩, hlt⟩ ↦
    ⟨x, hx₀, fun j hjs hne ↦ hx j ⟨hne, hjs⟩, hlt⟩,
    fun ⟨x, hx₀, hx, hlt⟩ ↦ ⟨x, ⟨hx₀, fun j hj ↦ hx j hj.2 hj.1⟩, hlt⟩⟩

/-- Finite set of strict-improvement support scenarios in `s`. -/
noncomputable def supportScenarioFinset (X₀ : Set X) (Xset : Ξ → Set X) (c : X → ℝ) {ι : Type*}
    (s : Finset ι) (ω : ι → Ξ) : Finset ι := by
  classical
  exact s.filter (IsSupportScenario X₀ Xset c s ω)

/-- Unfolded definition of `PaperLib.Optimization.supportScenarioFinset`. -/
theorem supportScenarioFinset_def (X₀ : Set X) (Xset : Ξ → Set X) (c : X → ℝ) {ι : Type*}
    (s : Finset ι) (ω : ι → Ξ) :
    supportScenarioFinset X₀ Xset c s ω = by
      classical
      exact s.filter (IsSupportScenario X₀ Xset c s ω) := by
  rfl

@[simp, grind =]
theorem mem_supportScenarioFinset_iff {X₀ : Set X} {Xset : Ξ → Set X} {c : X → ℝ} {ι : Type*}
    {s : Finset ι} {ω : ι → Ξ} {i : ι} :
    i ∈ supportScenarioFinset X₀ Xset c s ω ↔ IsSupportScenario X₀ Xset c s ω i := by
  dsimp only [supportScenarioFinset]
  classical
  rw [Finset.mem_filter]
  exact ⟨fun h ↦ h.2, fun h ↦ ⟨h.mem, h⟩⟩

/-- Every support scenario in `supportScenarioFinset` belongs to `s`. -/
theorem supportScenarioFinset_subset (X₀ : Set X) (Xset : Ξ → Set X) (c : X → ℝ) {ι : Type*}
    (s : Finset ι) (ω : ι → Ξ) :
    supportScenarioFinset X₀ Xset c s ω ⊆ s :=
  fun _ hi ↦ (mem_supportScenarioFinset_iff.mp hi).mem

@[simp]
theorem supportScenarioFinset_empty (X₀ : Set X) (Xset : Ξ → Set X) (c : X → ℝ) {ι : Type*}
    (ω : ι → Ξ) :
    supportScenarioFinset X₀ Xset c (∅ : Finset ι) ω = ∅ := by
  ext i
  simp only [mem_supportScenarioFinset_iff, Finset.notMem_empty, iff_false]
  exact fun h ↦ Finset.notMem_empty i h.mem

/-- Optimal-value characterization of `IsSupportScenario` when the full scenario feasible set is
nonempty and `c` is bounded below on the `i`-erased scenario feasible set. -/
theorem isSupportScenario_iff_sInf_lt {ι : Type*} [DecidableEq ι] {X₀ : Set X} {Xset : Ξ → Set X}
    {c : X → ℝ} {s : Finset ι} {ω : ι → Ξ} {i : ι}
    (hfeas : (scenarioFeasibleSet X₀ Xset s ω).Nonempty)
    (hbdd : BddBelow (c '' scenarioFeasibleSet X₀ Xset (s.erase i) ω)) :
    IsSupportScenario X₀ Xset c s ω i ↔
      i ∈ s ∧ sInf (c '' scenarioFeasibleSet X₀ Xset (s.erase i) ω) <
        sInf (c '' scenarioFeasibleSet X₀ Xset s ω) := by
  have hne : (c '' scenarioFeasibleSet X₀ Xset (s.erase i) ω).Nonempty :=
    (hfeas.mono (scenarioFeasibleSet_erase_superset X₀ Xset s ω i)).image c
  rw [isSupportScenario_iff, csInf_lt_iff hbdd hne]
  simp only [mem_image, exists_exists_and_eq_and]

/-- Solution-change characterization of `IsSupportScenario`: when `xStar` minimizes `c` on
`scenarioFeasibleSet X₀ Xset s ω` and `xStarErase` is the unique minimizer of `c` on
`scenarioFeasibleSet X₀ Xset (s.erase i) ω`, `i ∈ s` is a support scenario iff
`xStarErase ≠ xStar`. -/
theorem isSupportScenario_iff_ne_of_isMinOn_of_isUniqueMinOn {ι : Type*} [DecidableEq ι]
    {X₀ : Set X} {Xset : Ξ → Set X} {c : X → ℝ} {s : Finset ι} {ω : ι → Ξ} {i : ι}
    {xStar xStarErase : X} (hi : i ∈ s)
    (hxStar : xStar ∈ scenarioFeasibleSet X₀ Xset s ω)
    (hStar : IsMinOn c (scenarioFeasibleSet X₀ Xset s ω) xStar)
    (hErase : IsUniqueMinOn c (scenarioFeasibleSet X₀ Xset (s.erase i) ω) xStarErase) :
    IsSupportScenario X₀ Xset c s ω i ↔ xStarErase ≠ xStar := by
  have hsInf : sInf (c '' scenarioFeasibleSet X₀ Xset s ω) = c xStar :=
    IsLeast.csInf_eq ⟨mem_image_of_mem c hxStar, by rintro _ ⟨y, hy, rfl⟩; exact hStar hy⟩
  rw [isSupportScenario_iff, hsInf]
  constructor
  · rintro ⟨_, x, hx, hlt⟩ hEq
    subst hEq
    exact (hErase.le hx).not_gt hlt
  · intro hne
    have hxStarErase : xStar ∈ scenarioFeasibleSet X₀ Xset (s.erase i) ω :=
      scenarioFeasibleSet_erase_superset X₀ Xset s ω i hxStar
    exact ⟨hi, xStarErase, hErase.mem, hErase.lt_of_ne hxStarErase hne.symm⟩

/-- Symmetric unique-minimizer characterization of `IsSupportScenario` when both `xStar` and
`xStarErase` are unique minimizers on `s` and `s.erase i` respectively. -/
theorem isSupportScenario_iff_ne_of_isUniqueMin {ι : Type*} [DecidableEq ι] {X₀ : Set X}
    {Xset : Ξ → Set X} {c : X → ℝ} {s : Finset ι} {ω : ι → Ξ} {i : ι} {xStar xStarErase : X}
    (hi : i ∈ s) (hStar : IsUniqueMinOn c (scenarioFeasibleSet X₀ Xset s ω) xStar)
    (hErase : IsUniqueMinOn c (scenarioFeasibleSet X₀ Xset (s.erase i) ω) xStarErase) :
    IsSupportScenario X₀ Xset c s ω i ↔ xStarErase ≠ xStar :=
  isSupportScenario_iff_ne_of_isMinOn_of_isUniqueMinOn hi hStar.mem hStar.isMinOn hErase

/-- Empirical sample complexity (support cardinality)
`(supportScenarioFinset X₀ Xset c s ω).card`. -/
noncomputable def sampleComplexity (X₀ : Set X) (Xset : Ξ → Set X) (c : X → ℝ) {ι : Type*}
    (s : Finset ι) (ω : ι → Ξ) : ℕ :=
  (supportScenarioFinset X₀ Xset c s ω).card

/-- Unfolded definition of `PaperLib.Optimization.sampleComplexity`. -/
theorem sampleComplexity_def (X₀ : Set X) (Xset : Ξ → Set X) (c : X → ℝ) {ι : Type*}
    (s : Finset ι) (ω : ι → Ξ) :
    sampleComplexity X₀ Xset c s ω = (supportScenarioFinset X₀ Xset c s ω).card := by
  rfl

@[simp]
theorem sampleComplexity_empty (X₀ : Set X) (Xset : Ξ → Set X) (c : X → ℝ) {ι : Type*}
    (ω : ι → Ξ) :
    sampleComplexity X₀ Xset c (∅ : Finset ι) ω = 0 := by
  simp [sampleComplexity_def]

/-- Empirical sample complexity never exceeds the sample size `s.card`. -/
theorem sampleComplexity_le_card (X₀ : Set X) (Xset : Ξ → Set X) (c : X → ℝ) {ι : Type*}
    (s : Finset ι) (ω : ι → Ξ) :
    sampleComplexity X₀ Xset c s ω ≤ s.card :=
  Finset.card_le_card (supportScenarioFinset_subset X₀ Xset c s ω)

/-- Almost-sure Helly support bound `h`: for every sample size `N ≥ 1`, `P^N`-almost every sample
`ω : Fin N → Ξ` has `sampleComplexity X₀ Xset c Finset.univ ω ≤ h`. -/
def IsHellyBound [MeasurableSpace Ξ] (P : Measure Ξ) (X₀ : Set X) (Xset : Ξ → Set X)
    (c : X → ℝ) (h : ℕ) : Prop :=
  ∀ N : ℕ, 1 ≤ N →
    ∀ᵐ ω ∂Measure.pi (fun _ : Fin N ↦ P), sampleComplexity X₀ Xset c Finset.univ ω ≤ h

/-- Unfolded definition of `PaperLib.Optimization.IsHellyBound`. -/
theorem isHellyBound_def [MeasurableSpace Ξ] (P : Measure Ξ) (X₀ : Set X) (Xset : Ξ → Set X)
    (c : X → ℝ) (h : ℕ) :
    IsHellyBound P X₀ Xset c h ↔
      ∀ N : ℕ, 1 ≤ N →
        ∀ᵐ ω ∂Measure.pi (fun _ : Fin N ↦ P), sampleComplexity X₀ Xset c Finset.univ ω ≤ h := by
  exact Iff.rfl

@[grind =]
theorem isHellyBound_iff [MeasurableSpace Ξ] {P : Measure Ξ} {X₀ : Set X} {Xset : Ξ → Set X}
    {c : X → ℝ} {h : ℕ} :
    IsHellyBound P X₀ Xset c h ↔
      ∀ N : ℕ, 1 ≤ N →
        ∀ᵐ ω ∂Measure.pi (fun _ : Fin N ↦ P), sampleComplexity X₀ Xset c Finset.univ ω ≤ h := by
  exact Iff.rfl

/-- Upward monotonicity of `IsHellyBound` in the bound `h`. -/
theorem IsHellyBound.mono [MeasurableSpace Ξ] {P : Measure Ξ} {X₀ : Set X} {Xset : Ξ → Set X}
    {c : X → ℝ} {h₁ h₂ : ℕ} (hh : IsHellyBound P X₀ Xset c h₁) (hle : h₁ ≤ h₂) :
    IsHellyBound P X₀ Xset c h₂ := fun N hN ↦
  (hh N hN).mono fun _ hω ↦ hω.trans hle

/-- Helly's dimension: the least `h : ℕ` satisfying `IsHellyBound P X₀ Xset c h` (guarded in
downstream theorems by `{h | IsHellyBound P X₀ Xset c h}.Nonempty`). -/
noncomputable def hellyDimension [MeasurableSpace Ξ] (P : Measure Ξ) (X₀ : Set X)
    (Xset : Ξ → Set X) (c : X → ℝ) : ℕ :=
  sInf {h : ℕ | IsHellyBound P X₀ Xset c h}

/-- Unfolded definition of `PaperLib.Optimization.hellyDimension`. -/
theorem hellyDimension_def [MeasurableSpace Ξ] (P : Measure Ξ) (X₀ : Set X) (Xset : Ξ → Set X)
    (c : X → ℝ) :
    hellyDimension P X₀ Xset c = sInf {h : ℕ | IsHellyBound P X₀ Xset c h} := by
  rfl

/-- When at least one Helly bound exists, `hellyDimension` itself satisfies `IsHellyBound`. -/
theorem isHellyBound_hellyDimension [MeasurableSpace Ξ] {P : Measure Ξ} {X₀ : Set X}
    {Xset : Ξ → Set X} {c : X → ℝ} (hne : {h : ℕ | IsHellyBound P X₀ Xset c h}.Nonempty) :
    IsHellyBound P X₀ Xset c (hellyDimension P X₀ Xset c) :=
  Nat.sInf_mem hne

/-- `hellyDimension P X₀ Xset c ≤ h` for every Helly bound `h`. -/
theorem hellyDimension_le [MeasurableSpace Ξ] {P : Measure Ξ} {X₀ : Set X} {Xset : Ξ → Set X}
    {c : X → ℝ} {h : ℕ} (hh : IsHellyBound P X₀ Xset c h) :
    hellyDimension P X₀ Xset c ≤ h :=
  Nat.sInf_le hh

/-- Greatest-lower-bound characterization of `hellyDimension` when a Helly bound exists. -/
theorem le_hellyDimension_iff [MeasurableSpace Ξ] {P : Measure Ξ} {X₀ : Set X}
    {Xset : Ξ → Set X} {c : X → ℝ} {k : ℕ}
    (hne : {h : ℕ | IsHellyBound P X₀ Xset c h}.Nonempty) :
    k ≤ hellyDimension P X₀ Xset c ↔ ∀ h : ℕ, IsHellyBound P X₀ Xset c h → k ≤ h :=
  ⟨fun hk _ hh ↦ hk.trans (hellyDimension_le hh),
    fun hall ↦ hall _ (isHellyBound_hellyDimension hne)⟩

end SupportAndHelly

/-! ### Lagrangian KKT saddle-point dual support filter -/

section DualFilter
variable {X Ξ : Type*} {m : ℕ}

/-- Vector-inequality scenario feasible set `{x | ∀ r : Fin m, G x ξ r ≤ 0}`. -/
def ineqScenarioSet (G : X → Ξ → Fin m → ℝ) (ξ : Ξ) : Set X :=
  {x | ∀ r : Fin m, G x ξ r ≤ 0}

/-- Unfolded definition of `PaperLib.Optimization.ineqScenarioSet`. -/
theorem ineqScenarioSet_def (G : X → Ξ → Fin m → ℝ) (ξ : Ξ) :
    ineqScenarioSet G ξ = {x | ∀ r : Fin m, G x ξ r ≤ 0} := by
  rfl

@[grind =]
theorem mem_ineqScenarioSet_iff {G : X → Ξ → Fin m → ℝ} {ξ : Ξ} {x : X} :
    x ∈ ineqScenarioSet G ξ ↔ ∀ r : Fin m, G x ξ r ≤ 0 := by
  exact Iff.rfl

/-- Nonnegative Lagrangian KKT saddle-point certificate `(xStar, μStar)` for the scenario program
with base set `X₀`, vector inequality constraints `G x (ω i) r ≤ 0` (`i ∈ s`, `r : Fin m`), and
objective `c`. -/
def IsScenarioKKTSaddle (X₀ : Set X) (G : X → Ξ → Fin m → ℝ) (c : X → ℝ) {ι : Type*}
    (s : Finset ι) (ω : ι → Ξ) (xStar : X) (μStar : ι → Fin m → ℝ) : Prop :=
  xStar ∈ scenarioFeasibleSet X₀ (ineqScenarioSet G) s ω ∧
    (∀ i ∈ s, ∀ r : Fin m, 0 ≤ μStar i r) ∧
    ∑ i ∈ s, ∑ r : Fin m, μStar i r * G xStar (ω i) r = 0 ∧
    ∀ x ∈ X₀, c xStar ≤ c x + ∑ i ∈ s, ∑ r : Fin m, μStar i r * G x (ω i) r

/-- Unfolded definition of `PaperLib.Optimization.IsScenarioKKTSaddle`. -/
theorem isScenarioKKTSaddle_def (X₀ : Set X) (G : X → Ξ → Fin m → ℝ) (c : X → ℝ) {ι : Type*}
    (s : Finset ι) (ω : ι → Ξ) (xStar : X) (μStar : ι → Fin m → ℝ) :
    IsScenarioKKTSaddle X₀ G c s ω xStar μStar ↔
      xStar ∈ scenarioFeasibleSet X₀ (ineqScenarioSet G) s ω ∧
        (∀ i ∈ s, ∀ r : Fin m, 0 ≤ μStar i r) ∧
        ∑ i ∈ s, ∑ r : Fin m, μStar i r * G xStar (ω i) r = 0 ∧
        ∀ x ∈ X₀, c xStar ≤ c x + ∑ i ∈ s, ∑ r : Fin m, μStar i r * G x (ω i) r := by
  exact Iff.rfl

@[grind =]
theorem isScenarioKKTSaddle_iff {X₀ : Set X} {G : X → Ξ → Fin m → ℝ} {c : X → ℝ} {ι : Type*}
    {s : Finset ι} {ω : ι → Ξ} {xStar : X} {μStar : ι → Fin m → ℝ} :
    IsScenarioKKTSaddle X₀ G c s ω xStar μStar ↔
      xStar ∈ scenarioFeasibleSet X₀ (ineqScenarioSet G) s ω ∧
        (∀ i ∈ s, ∀ r : Fin m, 0 ≤ μStar i r) ∧
        ∑ i ∈ s, ∑ r : Fin m, μStar i r * G xStar (ω i) r = 0 ∧
        ∀ x ∈ X₀, c xStar ≤ c x + ∑ i ∈ s, ∑ r : Fin m, μStar i r * G x (ω i) r := by
  exact Iff.rfl

/-- Primal scenario feasibility of `xStar` from `IsScenarioKKTSaddle`. -/
theorem IsScenarioKKTSaddle.mem_feasible {X₀ : Set X} {G : X → Ξ → Fin m → ℝ} {c : X → ℝ}
    {ι : Type*} {s : Finset ι} {ω : ι → Ξ} {xStar : X} {μStar : ι → Fin m → ℝ}
    (h : IsScenarioKKTSaddle X₀ G c s ω xStar μStar) :
    xStar ∈ scenarioFeasibleSet X₀ (ineqScenarioSet G) s ω :=
  h.1

/-- Dual nonnegativity of `μStar` from `IsScenarioKKTSaddle`. -/
theorem IsScenarioKKTSaddle.dual_nonneg {X₀ : Set X} {G : X → Ξ → Fin m → ℝ} {c : X → ℝ}
    {ι : Type*} {s : Finset ι} {ω : ι → Ξ} {xStar : X} {μStar : ι → Fin m → ℝ}
    (h : IsScenarioKKTSaddle X₀ G c s ω xStar μStar) {i : ι} (hi : i ∈ s) (r : Fin m) :
    0 ≤ μStar i r :=
  h.2.1 i hi r

/-- Total complementary slackness identity from `IsScenarioKKTSaddle`. -/
theorem IsScenarioKKTSaddle.compl_slack {X₀ : Set X} {G : X → Ξ → Fin m → ℝ} {c : X → ℝ}
    {ι : Type*} {s : Finset ι} {ω : ι → Ξ} {xStar : X} {μStar : ι → Fin m → ℝ}
    (h : IsScenarioKKTSaddle X₀ G c s ω xStar μStar) :
    ∑ i ∈ s, ∑ r : Fin m, μStar i r * G xStar (ω i) r = 0 :=
  h.2.2.1

/-- Lagrangian saddle inequality from `IsScenarioKKTSaddle`. -/
theorem IsScenarioKKTSaddle.saddle_le {X₀ : Set X} {G : X → Ξ → Fin m → ℝ} {c : X → ℝ}
    {ι : Type*} {s : Finset ι} {ω : ι → Ξ} {xStar : X} {μStar : ι → Fin m → ℝ}
    (h : IsScenarioKKTSaddle X₀ G c s ω xStar μStar) {x : X} (hx : x ∈ X₀) :
    c xStar ≤ c x + ∑ i ∈ s, ∑ r : Fin m, μStar i r * G x (ω i) r :=
  h.2.2.2 x hx

/-- Pointwise complementary slackness `μStar i r * G xStar (ω i) r = 0` for all `i ∈ s` and
`r : Fin m`. -/
theorem IsScenarioKKTSaddle.mul_eq_zero {X₀ : Set X} {G : X → Ξ → Fin m → ℝ} {c : X → ℝ}
    {ι : Type*} {s : Finset ι} {ω : ι → Ξ} {xStar : X} {μStar : ι → Fin m → ℝ}
    (h : IsScenarioKKTSaddle X₀ G c s ω xStar μStar) {i : ι} (hi : i ∈ s) (r : Fin m) :
    μStar i r * G xStar (ω i) r = 0 := by
  have hterm_nonpos : ∀ j ∈ s, ∀ q : Fin m, μStar j q * G xStar (ω j) q ≤ 0 := fun j hj q ↦
    mul_nonpos_of_nonneg_of_nonpos (h.dual_nonneg hj q)
      ((mem_scenarioFeasibleSet_iff.mp h.mem_feasible).2 j hj q)
  have hinner_eq : ∑ q : Fin m, μStar i q * G xStar (ω i) q = 0 := by
    have hneg : ∑ j ∈ s, -(∑ q : Fin m, μStar j q * G xStar (ω j) q) = 0 := by
      rw [Finset.sum_neg_distrib, h.compl_slack, neg_zero]
    have hnonneg : ∀ j ∈ s, 0 ≤ -(∑ q : Fin m, μStar j q * G xStar (ω j) q) := fun j hj ↦
      neg_nonneg.mpr (Finset.sum_nonpos fun q _ ↦ hterm_nonpos j hj q)
    exact neg_eq_zero.mp ((Finset.sum_eq_zero_iff_of_nonneg hnonneg).mp hneg i hi)
  have hneg_r : ∑ q : Fin m, -(μStar i q * G xStar (ω i) q) = 0 := by
    rw [Finset.sum_neg_distrib, hinner_eq, neg_zero]
  exact neg_eq_zero.mp ((Finset.sum_eq_zero_iff_of_nonneg fun q _ ↦
    neg_nonneg.mpr (hterm_nonpos i hi q)).mp hneg_r r (Finset.mem_univ r))

/-- Active dual scenario subset `{i ∈ s | μStar i ≠ 0}` carrying nonzero KKT multiplier vectors. -/
noncomputable def activeDualScenarios {ι : Type*} (s : Finset ι) (μStar : ι → Fin m → ℝ) :
    Finset ι := by
  classical
  exact s.filter fun i ↦ μStar i ≠ 0

/-- Unfolded definition of `PaperLib.Optimization.activeDualScenarios`. -/
theorem activeDualScenarios_def {ι : Type*} (s : Finset ι) (μStar : ι → Fin m → ℝ) :
    activeDualScenarios s μStar = by
      classical
      exact s.filter fun i ↦ μStar i ≠ 0 := by
  rfl

@[simp, grind =]
theorem mem_activeDualScenarios_iff {ι : Type*} {s : Finset ι} {μStar : ι → Fin m → ℝ} {i : ι} :
    i ∈ activeDualScenarios s μStar ↔ i ∈ s ∧ μStar i ≠ 0 := by
  dsimp only [activeDualScenarios]
  classical
  rw [Finset.mem_filter]

/-- Every active dual scenario belongs to `s`. -/
theorem activeDualScenarios_subset {ι : Type*} (s : Finset ι) (μStar : ι → Fin m → ℝ) :
    activeDualScenarios s μStar ⊆ s :=
  fun _ hi ↦ (mem_activeDualScenarios_iff.mp hi).1

@[simp]
theorem activeDualScenarios_empty {ι : Type*} (μStar : ι → Fin m → ℝ) :
    activeDualScenarios (∅ : Finset ι) μStar = ∅ := by
  ext i; simp

/-- Reduced dual-filtered support-search set `{i ∈ activeDualScenarios s μStar | ∃ x ∈
scenarioFeasibleSet X₀ (ineqScenarioSet G) ((activeDualScenarios s μStar).erase i) ω,
c x < c xStar}`. -/
noncomputable def dualSupportSearch (X₀ : Set X) (G : X → Ξ → Fin m → ℝ) (c : X → ℝ) {ι : Type*}
    (s : Finset ι) (ω : ι → Ξ) (xStar : X) (μStar : ι → Fin m → ℝ) : Finset ι := by
  classical
  exact (activeDualScenarios s μStar).filter fun i ↦
    ∃ x ∈ scenarioFeasibleSet X₀ (ineqScenarioSet G) ((activeDualScenarios s μStar).erase i) ω,
      c x < c xStar

/-- Explicit formula for `PaperLib.Optimization.dualSupportSearch` under `[DecidableEq ι]`. -/
theorem dualSupportSearch_def {ι : Type*} [DecidableEq ι] (X₀ : Set X) (G : X → Ξ → Fin m → ℝ)
    (c : X → ℝ) (s : Finset ι) (ω : ι → Ξ) (xStar : X) (μStar : ι → Fin m → ℝ) :
    dualSupportSearch X₀ G c s ω xStar μStar = by
      classical
      exact (activeDualScenarios s μStar).filter fun i ↦
        ∃ x ∈ scenarioFeasibleSet X₀ (ineqScenarioSet G) ((activeDualScenarios s μStar).erase i) ω,
          c x < c xStar := by
  dsimp only [dualSupportSearch]
  classical
  ext i
  simp only [Finset.mem_filter]
  refine and_congr_right fun _ ↦ ?_
  obtain rfl : Classical.decEq ι = ‹DecidableEq ι› := Subsingleton.elim _ _
  rfl

@[grind =]
theorem mem_dualSupportSearch_iff {ι : Type*} [DecidableEq ι] {X₀ : Set X}
    {G : X → Ξ → Fin m → ℝ} {c : X → ℝ} {s : Finset ι} {ω : ι → Ξ} {xStar : X}
    {μStar : ι → Fin m → ℝ} {i : ι} :
    i ∈ dualSupportSearch X₀ G c s ω xStar μStar ↔
      i ∈ activeDualScenarios s μStar ∧
        ∃ x ∈ scenarioFeasibleSet X₀ (ineqScenarioSet G)
          ((activeDualScenarios s μStar).erase i) ω, c x < c xStar := by
  dsimp only [dualSupportSearch]
  classical
  rw [Finset.mem_filter]
  refine and_congr_right fun _ ↦ ?_
  obtain rfl : Classical.decEq ι = ‹DecidableEq ι› := Subsingleton.elim _ _
  rfl

/-- `dualSupportSearch` is contained in `activeDualScenarios`. -/
theorem dualSupportSearch_subset_activeDualScenarios (X₀ : Set X) (G : X → Ξ → Fin m → ℝ)
    (c : X → ℝ) {ι : Type*} (s : Finset ι) (ω : ι → Ξ) (xStar : X) (μStar : ι → Fin m → ℝ) :
    dualSupportSearch X₀ G c s ω xStar μStar ⊆ activeDualScenarios s μStar := by
  classical
  intro i hi
  exact (mem_dualSupportSearch_iff.mp hi).1

/-- `dualSupportSearch` is contained in `s`. -/
theorem dualSupportSearch_subset (X₀ : Set X) (G : X → Ξ → Fin m → ℝ) (c : X → ℝ) {ι : Type*}
    (s : Finset ι) (ω : ι → Ξ) (xStar : X) (μStar : ι → Fin m → ℝ) :
    dualSupportSearch X₀ G c s ω xStar μStar ⊆ s :=
  (dualSupportSearch_subset_activeDualScenarios X₀ G c s ω xStar μStar).trans
    (activeDualScenarios_subset s μStar)

@[simp]
theorem dualSupportSearch_empty (X₀ : Set X) (G : X → Ξ → Fin m → ℝ) (c : X → ℝ) {ι : Type*}
    (ω : ι → Ξ) (xStar : X) (μStar : ι → Fin m → ℝ) :
    dualSupportSearch X₀ G c (∅ : Finset ι) ω xStar μStar = ∅ :=
  Finset.subset_empty.mp (dualSupportSearch_subset X₀ G c ∅ ω xStar μStar)

/-- Global optimality of `xStar` on the reduced feasible set indexed by `activeDualScenarios`:
every `x ∈ scenarioFeasibleSet X₀ (ineqScenarioSet G) (activeDualScenarios s μStar) ω` satisfies
`c xStar ≤ c x`. -/
theorem IsScenarioKKTSaddle.le_on_activeDualScenarios {X₀ : Set X} {G : X → Ξ → Fin m → ℝ}
    {c : X → ℝ} {ι : Type*} {s : Finset ι} {ω : ι → Ξ} {xStar : X} {μStar : ι → Fin m → ℝ}
    (h : IsScenarioKKTSaddle X₀ G c s ω xStar μStar) {x : X}
    (hx : x ∈ scenarioFeasibleSet X₀ (ineqScenarioSet G) (activeDualScenarios s μStar) ω) :
    c xStar ≤ c x := by
  obtain ⟨hx₀, hx_act⟩ := mem_scenarioFeasibleSet_iff.mp hx
  have hsum_nonpos : ∑ i ∈ s, ∑ r : Fin m, μStar i r * G x (ω i) r ≤ 0 :=
    Finset.sum_nonpos fun i hi ↦ by
      by_cases hμ : μStar i = 0
      · simp [hμ]
      · exact Finset.sum_nonpos fun r _ ↦
          mul_nonpos_of_nonneg_of_nonpos (h.dual_nonneg hi r)
            (hx_act i (mem_activeDualScenarios_iff.mpr ⟨hi, hμ⟩) r)
  linarith [h.saddle_le hx₀]

/-- Global optimality of `xStar` on `scenarioFeasibleSet X₀ (ineqScenarioSet G) s ω`. -/
theorem IsScenarioKKTSaddle.le_on_scenarioFeasibleSet {X₀ : Set X} {G : X → Ξ → Fin m → ℝ}
    {c : X → ℝ} {ι : Type*} {s : Finset ι} {ω : ι → Ξ} {xStar : X} {μStar : ι → Fin m → ℝ}
    (h : IsScenarioKKTSaddle X₀ G c s ω xStar μStar) {x : X}
    (hx : x ∈ scenarioFeasibleSet X₀ (ineqScenarioSet G) s ω) :
    c xStar ≤ c x :=
  h.le_on_activeDualScenarios (scenarioFeasibleSet_anti (activeDualScenarios_subset s μStar) hx)

/-- Optimal value identity `sInf (c '' scenarioFeasibleSet X₀ (ineqScenarioSet G) s ω) = c xStar`
for a nonnegative scenario KKT saddle point. -/
theorem IsScenarioKKTSaddle.sInf_scenarioFeasibleSet_eq {X₀ : Set X} {G : X → Ξ → Fin m → ℝ}
    {c : X → ℝ} {ι : Type*} {s : Finset ι} {ω : ι → Ξ} {xStar : X} {μStar : ι → Fin m → ℝ}
    (h : IsScenarioKKTSaddle X₀ G c s ω xStar μStar) :
    sInf (c '' scenarioFeasibleSet X₀ (ineqScenarioSet G) s ω) = c xStar :=
  IsLeast.csInf_eq ⟨mem_image_of_mem c h.mem_feasible,
    by rintro _ ⟨x, hx, rfl⟩; exact h.le_on_scenarioFeasibleSet hx⟩

/-- Optimal value identity `sInf (c '' scenarioFeasibleSet ... (activeDualScenarios s μStar) ω) =
c xStar` for a nonnegative scenario KKT saddle point. -/
theorem IsScenarioKKTSaddle.sInf_activeDualScenarios_eq {X₀ : Set X} {G : X → Ξ → Fin m → ℝ}
    {c : X → ℝ} {ι : Type*} {s : Finset ι} {ω : ι → Ξ} {xStar : X} {μStar : ι → Fin m → ℝ}
    (h : IsScenarioKKTSaddle X₀ G c s ω xStar μStar) :
    sInf (c '' scenarioFeasibleSet X₀ (ineqScenarioSet G) (activeDualScenarios s μStar) ω) =
      c xStar :=
  IsLeast.csInf_eq
    ⟨mem_image_of_mem c
        (scenarioFeasibleSet_anti (activeDualScenarios_subset s μStar) h.mem_feasible),
      by rintro _ ⟨x, hx, rfl⟩; exact h.le_on_activeDualScenarios hx⟩

/-- Geng–Xie–Modarresi KKT dual support filter: every strict-improvement support scenario belongs
to `dualSupportSearch X₀ G c s ω xStar μStar` (and hence to `activeDualScenarios s μStar`). -/
theorem IsScenarioKKTSaddle.supportScenarioFinset_subset_dualSupportSearch {X₀ : Set X}
    {G : X → Ξ → Fin m → ℝ} {c : X → ℝ} {ι : Type*} {s : Finset ι} {ω : ι → Ξ} {xStar : X}
    {μStar : ι → Fin m → ℝ} (h : IsScenarioKKTSaddle X₀ G c s ω xStar μStar) :
    supportScenarioFinset X₀ (ineqScenarioSet G) c s ω ⊆
      dualSupportSearch X₀ G c s ω xStar μStar := by
  classical
  intro i hi
  obtain ⟨_, x, hx, hlt⟩ := isSupportScenario_iff.mp (mem_supportScenarioFinset_iff.mp hi)
  rw [h.sInf_scenarioFeasibleSet_eq] at hlt
  have hi_act : i ∈ activeDualScenarios s μStar := by
    by_contra hni
    have hsub : activeDualScenarios s μStar ⊆ s.erase i := fun j hj ↦
      Finset.mem_erase.mpr ⟨fun hji ↦ hni (hji ▸ hj), (activeDualScenarios_subset s μStar) hj⟩
    exact (h.le_on_activeDualScenarios (scenarioFeasibleSet_anti hsub hx)).not_gt hlt
  have herase_sub : (activeDualScenarios s μStar).erase i ⊆ s.erase i :=
    Finset.erase_subset_erase i (activeDualScenarios_subset s μStar)
  exact mem_dualSupportSearch_iff.mpr ⟨hi_act, x, scenarioFeasibleSet_anti herase_sub hx, hlt⟩

/-- Exactness of the KKT dual support filter: when every `i ∈ dualSupportSearch ...` admits a
witness in `scenarioFeasibleSet X₀ (ineqScenarioSet G) (s.erase i) ω` strictly improving `c xStar`,
`dualSupportSearch` coincides with `supportScenarioFinset`. -/
theorem IsScenarioKKTSaddle.dualSupportSearch_eq_supportScenarioFinset {ι : Type*}
    [DecidableEq ι] {X₀ : Set X} {G : X → Ξ → Fin m → ℝ} {c : X → ℝ} {s : Finset ι} {ω : ι → Ξ}
    {xStar : X} {μStar : ι → Fin m → ℝ} (h : IsScenarioKKTSaddle X₀ G c s ω xStar μStar)
    (hobst : ∀ i ∈ dualSupportSearch X₀ G c s ω xStar μStar,
      ∃ x ∈ scenarioFeasibleSet X₀ (ineqScenarioSet G) (s.erase i) ω, c x < c xStar) :
    dualSupportSearch X₀ G c s ω xStar μStar =
      supportScenarioFinset X₀ (ineqScenarioSet G) c s ω := by
  refine Finset.Subset.antisymm (fun i hi ↦ ?_) h.supportScenarioFinset_subset_dualSupportSearch
  obtain ⟨x, hx, hlt⟩ := hobst i hi
  exact mem_supportScenarioFinset_iff.mpr
    (isSupportScenario_iff.mpr ⟨dualSupportSearch_subset X₀ G c s ω xStar μStar hi,
      x, hx, h.sInf_scenarioFeasibleSet_eq.symm ▸ hlt⟩)

end DualFilter

/-! ### Concrete one-dimensional dual-filtered scenario benchmark -/

section Benchmark

/-- Base domain `[0, 10]` for the one-dimensional scenario benchmark. -/
def saBenchmarkX0 : Set ℝ := Set.Icc 0 10

/-- Unfolded definition of `PaperLib.Optimization.saBenchmarkX0`. -/
theorem saBenchmarkX0_def : saBenchmarkX0 = Set.Icc 0 10 := by rfl

/-- Scalar inequality constraint `G x ξ 0 = ξ - x` (`ξ ≤ x`) for the scenario benchmark. -/
def saBenchmarkG (x ξ : ℝ) (_ : Fin 1) : ℝ := ξ - x

/-- Unfolded definition of `PaperLib.Optimization.saBenchmarkG`. -/
theorem saBenchmarkG_def (x ξ : ℝ) (r : Fin 1) : saBenchmarkG x ξ r = ξ - x := by rfl

@[simp, grind =]
theorem saBenchmarkG_apply (x ξ : ℝ) (r : Fin 1) : saBenchmarkG x ξ r = ξ - x := by rfl

/-- Two-scenario sample `ω = ![3, 5]` on `Fin 2`. -/
def saBenchmarkOmega : Fin 2 → ℝ := ![3, 5]

/-- Unfolded definition of `PaperLib.Optimization.saBenchmarkOmega`. -/
theorem saBenchmarkOmega_def : saBenchmarkOmega = ![3, 5] := by rfl

/-- KKT multiplier vector `μStar 0 0 = 0`, `μStar 1 0 = 1` for the scenario benchmark. -/
def saBenchmarkMu (i : Fin 2) (_ : Fin 1) : ℝ := if i = 1 then 1 else 0

/-- Unfolded definition of `PaperLib.Optimization.saBenchmarkMu`. -/
theorem saBenchmarkMu_def (i : Fin 2) (r : Fin 1) :
    saBenchmarkMu i r = if i = 1 then 1 else 0 := by rfl

@[simp, grind =]
theorem saBenchmarkMu_apply (i : Fin 2) (r : Fin 1) :
    saBenchmarkMu i r = if i = 1 then 1 else 0 := by rfl

/-- `(5, saBenchmarkMu)` is a nonnegative scenario KKT saddle point on `s = {0, 1}`. -/
theorem isScenarioKKTSaddle_saBenchmark :
    IsScenarioKKTSaddle saBenchmarkX0 saBenchmarkG (fun x ↦ x) ({0, 1} : Finset (Fin 2))
      saBenchmarkOmega 5 saBenchmarkMu := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · simp only [mem_scenarioFeasibleSet_iff, saBenchmarkX0_def, mem_Icc, Finset.mem_insert,
      Finset.mem_singleton, mem_ineqScenarioSet_iff, saBenchmarkG_apply, saBenchmarkOmega_def]
    refine ⟨⟨by norm_num, by norm_num⟩, fun i hi _ ↦ ?_⟩
    rcases hi with rfl | rfl <;> norm_num
  · intro i hi _
    rcases Finset.mem_insert.mp hi with rfl | hi1
    · norm_num [saBenchmarkMu_apply]
    · rw [Finset.mem_singleton.mp hi1]; norm_num [saBenchmarkMu_apply]
  · simp [saBenchmarkOmega_def]
  · intro x _
    simp only [Finset.sum_pair (by decide : (0 : Fin 2) ≠ 1), Fin.sum_univ_one,
      saBenchmarkMu_apply, saBenchmarkG_apply, saBenchmarkOmega_def]
    norm_num

/-- Active dual scenario set on the benchmark is `{1}`. -/
theorem activeDualScenarios_saBenchmark :
    activeDualScenarios ({0, 1} : Finset (Fin 2)) saBenchmarkMu = {1} := by
  ext i
  have hi : i = 0 ∨ i = 1 := by fin_cases i <;> simp
  rcases hi with rfl | rfl
  · simp only [mem_activeDualScenarios_iff, Finset.mem_singleton, Fin.zero_ne_one, iff_false,
      not_and]
    intro _ hne
    exact hne (funext fun _ ↦ rfl)
  · simp only [mem_activeDualScenarios_iff, Finset.mem_insert, Finset.mem_singleton, or_true,
      true_and, iff_true]
    intro h0
    have h1 := congrFun h0 0
    norm_num [saBenchmarkMu_apply] at h1

/-- Exact support-scenario finset on the benchmark is `{1}`. -/
theorem supportScenarioFinset_saBenchmark :
    supportScenarioFinset saBenchmarkX0 (ineqScenarioSet saBenchmarkG) (fun x ↦ x)
      ({0, 1} : Finset (Fin 2)) saBenchmarkOmega = {1} := by
  have hsInf := isScenarioKKTSaddle_saBenchmark.sInf_scenarioFeasibleSet_eq
  ext i
  have hi : i = 0 ∨ i = 1 := by fin_cases i <;> simp
  rcases hi with rfl | rfl
  · simp only [mem_supportScenarioFinset_iff, isSupportScenario_iff, hsInf, Finset.mem_singleton,
      Fin.zero_ne_one, iff_false, not_and, not_exists]
    intro _ x hx
    have hx1 : ∀ r : Fin 1, saBenchmarkG x (saBenchmarkOmega 1) r ≤ 0 :=
      (mem_scenarioFeasibleSet_iff.mp hx).2 1 (by decide)
    have hx5 : 5 - x ≤ 0 := by simpa [saBenchmarkG_apply, saBenchmarkOmega_def] using hx1 0
    linarith
  · simp only [mem_supportScenarioFinset_iff, isSupportScenario_iff, hsInf, Finset.mem_insert,
      Finset.mem_singleton, or_true, true_and, iff_true]
    refine ⟨3, ?_, by norm_num⟩
    simp only [mem_scenarioFeasibleSet_iff, saBenchmarkX0_def, mem_Icc, mem_ineqScenarioSet_iff,
      saBenchmarkG_apply, saBenchmarkOmega_def]
    refine ⟨⟨by norm_num, by norm_num⟩, fun j hj _ ↦ ?_⟩
    have hj0 : j = 0 := by
      fin_cases j
      · rfl
      · simp at hj
    subst hj0
    norm_num

/-- Empirical sample complexity on the benchmark equals `1`. -/
theorem sampleComplexity_saBenchmark :
    sampleComplexity saBenchmarkX0 (ineqScenarioSet saBenchmarkG) (fun x ↦ x)
      ({0, 1} : Finset (Fin 2)) saBenchmarkOmega = 1 := by
  rw [sampleComplexity_def, supportScenarioFinset_saBenchmark, Finset.card_singleton]

/-- Reduced dual-filtered support-search finset on the benchmark equals `{1}`. -/
theorem dualSupportSearch_saBenchmark :
    dualSupportSearch saBenchmarkX0 saBenchmarkG (fun x ↦ x) ({0, 1} : Finset (Fin 2))
      saBenchmarkOmega 5 saBenchmarkMu = {1} :=
  Finset.Subset.antisymm
    ((dualSupportSearch_subset_activeDualScenarios _ _ _ _ _ _ _).trans
      activeDualScenarios_saBenchmark.le)
    (supportScenarioFinset_saBenchmark.symm.le.trans
      isScenarioKKTSaddle_saBenchmark.supportScenarioFinset_subset_dualSupportSearch)

end Benchmark

end PaperLib.Optimization
