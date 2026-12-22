module

public import PaperLib.Dynamics.HomogeneousTeichmullerRigidity.AffineStratum
public import PaperLib.Meta.Megatheorem

import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Topology.Algebra.ProperAction.Basic
import PaperLib.Dynamics.HomogeneousTeichmullerRigidity.UnimodularLattice
import PaperLib.Dynamics.HomogeneousTeichmullerRigidity.UnipotentFlow

/-!
# Eskin–Mirzakhani–Mohammadi Uniform and Pointwise Parabolic Equidistribution

This pillar leaf module declares the Eskin–Mirzakhani–Mohammadi uniform parabolic Cesàro
equidistribution `megatheorem` on canonical `Dynamics.TranslationStructure`-modeled Abelian
differential strata (`Dynamics.IsAbelianStratum`), deduces pointwise parabolic equidistribution as a
`@[megatheorem_corollary]`, and provides unconditional constant-observable base-case and
hypothesis-sharpness theorems under standard Lean axioms.

## Main results

- `PaperLib.Dynamics.eskinMirzakhaniMohammadi_uniformParabolicEquidistribution`: canonical
  `megatheorem` pillar (Eskin–Mirzakhani–Mohammadi 2015, Section 2) asserting that for every point
  `x₀` on `Dynamics.unitAreaLocus A`, there exists an affine invariant probability measure `ν` with
  topological support `closure (MulAction.orbit upperParabolicSubgroup x₀)` to which the parabolic
  Følner averages `Dynamics.parabolicOrbitAverage x S₀ T ψ` converge uniformly over compact subsets
  `K ⊆ ν.support` outside any open neighborhood of finitely many proper parabolic orbit closures.
- `PaperLib.Dynamics.eskinMirzakhaniMohammadi_parabolicEquidistribution`: `@[megatheorem_corollary]`
  deducing pointwise parabolic Cesàro equidistribution (Eskin–Mirzakhani–Mohammadi 2015, Section 2,
  Theorems 2.1 and 2.2) from uniform parabolic equidistribution.
- `PaperLib.Dynamics.parabolicOrbitAverage_const_tendsto`,
  `PaperLib.Dynamics.uniformParabolicEquidistribution_const`: unconditional constant-observable base
  cases under standard Lean axioms.
- `PaperLib.Dynamics.not_parabolicEquidistribution_torusPeriodCone`: sharpness counterexample
  under standard Lean axioms showing that replacing `IsAbelianStratum` by the non-compact integral
  period manifold `Dynamics.TorusPeriodCone` causes parabolic equidistribution to fail for every
  Borel probability measure.
- `PaperLib.Dynamics.not_parabolicEquidistribution_zero_window`: sharpness counterexample under
  standard Lean axioms showing that the window positivity hypothesis `0 < S₀` cannot be dropped.
- `PaperLib.Dynamics.not_uniformParabolicEquidistribution_noncompact`: sharpness counterexample
  under standard Lean axioms showing that compactness of `K` cannot be dropped even on the genus-$1$
  unit-area torus stratum `Dynamics.UnitAreaTorusStratum`.

## References

- A. Eskin, M. Mirzakhani, and A. Mohammadi, *Isolation, equidistribution, and orbit closures for
  the $\mathrm{SL}(2, \mathbb{R})$ action on moduli space*, Ann. of Math. (2) **182** (2015),
  no. 2, 673–721, Section 2, `doi:10.4007/annals.2015.182.2.7`.
- A. Eskin and M. Mirzakhani, *Invariant and stationary measures for the
  $\mathrm{SL}(2, \mathbb{R})$ action on Moduli space*, Publ. Math. Inst. Hautes Études Sci.
  **127** (2018), 95–324, `doi:10.1007/s10240-018-0099-2`.
- A. Wright, *Translation surfaces and their orbit closures: An introduction for a broad audience*,
  EMS Surv. Math. Sci. **2** (2015), no. 1, 63–108, `doi:10.4171/emss/9`.
- A. Zorich, *Flat surfaces*, in *Frontiers in Number Theory, Physics, and Geometry I*,
  Springer-Verlag, Berlin, 2006, 437–583, `doi:10.1007/978-3-540-31347-2_13`.
-/

public section

noncomputable section

open BoundedContinuousFunction Dynamics Filter MeasureTheory Set Topology
open scoped Dynamics ENNReal MatrixGroups

namespace PaperLib.Dynamics

/-! ### 1. Canonical Eskin–Mirzakhani–Mohammadi uniform parabolic equidistribution megatheorem -/

/-- **Eskin–Mirzakhani–Mohammadi Uniform Parabolic Equidistribution Theorem** (A. Eskin,
M. Mirzakhani, and A. Mohammadi, *Isolation, equidistribution, and orbit closures for the
$\mathrm{SL}(2, \mathbb{R})$ action on moduli space*, Ann. of Math. (2) **182** (2015), no. 2,
673–721, Section 2, `doi:10.4007/annals.2015.182.2.7`): on any canonical
`TranslationStructure`-modeled Abelian differential stratum `(X, A)` (`IsAbelianStratum g κ A`),
for every `x₀ : unitAreaLocus A`, there exists an affine invariant probability measure
`ν : Measure (unitAreaLocus A)` such that:
1. `IsAffineInvariantMeasure (abelianPeriodDim g m) A ν`;
2. `ν.support = closure (MulAction.orbit upperParabolicSubgroup x₀)`; and
3. for every compact subset `K ⊆ ν.support`, every `S₀ > 0`, every bounded continuous observable
   `ψ : unitAreaLocus A →ᵇ ℝ`, and every `ε > 0`, there exist finitely many points
   `y : Fin k → unitAreaLocus A` whose parabolic orbit closures are proper subsets of `ν.support`,
   such that for every open neighborhood `U` of
   `⋃ i, closure (MulAction.orbit upperParabolicSubgroup (y i))`, there exists `T₀ : ℝ` such that
   `|parabolicOrbitAverage x S₀ T ψ - ∫ z, ψ z ∂ν| < ε` for all `x ∈ K \ U` and all `T ≥ T₀`. -/
megatheorem eskinMirzakhaniMohammadi_uniformParabolicEquidistribution (g : ℕ) {m : ℕ}
    (κ : Fin m → ℕ) {X : Type*} [TopologicalSpace X] [T2Space X] [LocallyCompactSpace X]
    [SecondCountableTopology X] [MeasurableSpace X] [BorelSpace X]
    [ChartedSpace (PeriodSpace (abelianPeriodDim g m)) X]
    [MulAction SL(2, ℝ) X] [MulAction {r : ℝ // 0 < r} X]
    (A : X → ℝ) [hS : IsAbelianStratum g κ A] (x₀ : unitAreaLocus A) :
    let _ : IsIntegralPeriodManifold (abelianPeriodDim g m) X A := hS.periodManifold
    let _ : MulAction SL(2, ℝ) (unitAreaLocus A) :=
      unitAreaSpecialLinearAct A hS.periodManifold.area_sl2_invariant
    ∃ ν : Measure (unitAreaLocus A),
      IsAffineInvariantMeasure (abelianPeriodDim g m) A ν ∧
      ν.support = closure (MulAction.orbit upperParabolicSubgroup x₀) ∧
      ∀ {K : Set (unitAreaLocus A)}, IsCompact K → K ⊆ ν.support →
      ∀ {S₀ : ℝ}, 0 < S₀ → ∀ ψ : unitAreaLocus A →ᵇ ℝ, ∀ {ε : ℝ}, 0 < ε →
        ∃ (k : ℕ) (y : Fin k → unitAreaLocus A),
          (∀ i, closure (MulAction.orbit upperParabolicSubgroup (y i)) ⊂ ν.support) ∧
          ∀ {U : Set (unitAreaLocus A)}, IsOpen U →
            (⋃ i : Fin k, closure (MulAction.orbit upperParabolicSubgroup (y i))) ⊆ U →
            ∃ T₀ : ℝ, ∀ x ∈ K \ U, ∀ T : ℝ, T₀ ≤ T →
              |parabolicOrbitAverage x S₀ T ψ - ∫ z, ψ z ∂ν| < ε

/-- **Eskin–Mirzakhani–Mohammadi Parabolic Equidistribution Theorem** (A. Eskin, M. Mirzakhani,
and A. Mohammadi, *Isolation, equidistribution, and orbit closures for the
$\mathrm{SL}(2, \mathbb{R})$ action on moduli space*, Ann. of Math. (2) **182** (2015), no. 2,
673–721, Section 2, Theorems 2.1 and 2.2, `doi:10.4007/annals.2015.182.2.7`): on any canonical
`TranslationStructure`-modeled Abelian differential stratum `(X, A)` (`IsAbelianStratum g κ A`),
for every `x : unitAreaLocus A`, there exists an affine invariant probability measure
`ν : Measure (unitAreaLocus A)` such that:
1. `IsAffineInvariantMeasure (abelianPeriodDim g m) A ν`;
2. `ν.support = closure (MulAction.orbit upperParabolicSubgroup x)`; and
3. for every `S₀ > 0` and every bounded continuous observable `ψ : unitAreaLocus A →ᵇ ℝ`, the
   parabolic Følner averages `parabolicOrbitAverage x S₀ T ψ` converge to `∫ y, ψ y ∂ν` as
   `T → +∞`.
Deduced from `eskinMirzakhaniMohammadi_uniformParabolicEquidistribution`. -/
@[megatheorem_corollary]
theorem eskinMirzakhaniMohammadi_parabolicEquidistribution (g : ℕ) {m : ℕ} (κ : Fin m → ℕ)
    {X : Type*} [TopologicalSpace X] [T2Space X] [LocallyCompactSpace X]
    [SecondCountableTopology X] [MeasurableSpace X] [BorelSpace X]
    [ChartedSpace (PeriodSpace (abelianPeriodDim g m)) X]
    [MulAction SL(2, ℝ) X] [MulAction {r : ℝ // 0 < r} X]
    (A : X → ℝ) [hS : IsAbelianStratum g κ A] (x : unitAreaLocus A) :
    let _ : IsIntegralPeriodManifold (abelianPeriodDim g m) X A := hS.periodManifold
    let _ : MulAction SL(2, ℝ) (unitAreaLocus A) :=
      unitAreaSpecialLinearAct A hS.periodManifold.area_sl2_invariant
    ∃ ν : Measure (unitAreaLocus A),
      IsAffineInvariantMeasure (abelianPeriodDim g m) A ν ∧
        ν.support = closure (MulAction.orbit upperParabolicSubgroup x) ∧
        ∀ {S₀ : ℝ}, 0 < S₀ → ∀ ψ : unitAreaLocus A →ᵇ ℝ,
          Tendsto (fun T : ℝ ↦ parabolicOrbitAverage x S₀ T ψ) atTop (𝓝 (∫ y, ψ y ∂ν)) := by
  let _ : IsIntegralPeriodManifold (abelianPeriodDim g m) X A := hS.periodManifold
  let _ : MulAction SL(2, ℝ) (unitAreaLocus A) :=
    unitAreaSpecialLinearAct A hS.periodManifold.area_sl2_invariant
  have _ : ContinuousSMul SL(2, ℝ) X := hS.periodManifold.continuousSMul_sl2
  have hcont_sl2 : ContinuousSMul SL(2, ℝ) (unitAreaLocus A) :=
    ⟨(continuous_fst.smul (continuous_subtypeVal.comp continuous_snd)).subtype_mk _⟩
  obtain ⟨ν, hν_aff, hν_supp, hunif⟩ :=
    eskinMirzakhaniMohammadi_uniformParabolicEquidistribution g κ A x
  refine ⟨ν, hν_aff, hν_supp, fun {S₀} hS₀ ψ ↦ ?_⟩
  rw [Metric.tendsto_atTop]
  intro ε hε
  have hx_supp : x ∈ ν.support := by
    rw [hν_supp]
    exact subset_closure (MulAction.mem_orbit_self x)
  obtain ⟨k, y, hproper, hbound⟩ :=
    hunif isCompact_singleton (Set.singleton_subset_iff.mpr hx_supp) hS₀ ψ hε
  have hx_not_mem : x ∉ ⋃ i : Fin k, closure (MulAction.orbit upperParabolicSubgroup (y i)) := by
    rw [Set.mem_iUnion]
    rintro ⟨i, hxi⟩
    have hsub_orb : MulAction.orbit upperParabolicSubgroup x ⊆
        closure (MulAction.orbit upperParabolicSubgroup (y i)) := by
      rintro _ ⟨p, rfl⟩
      have hcont_p : Continuous (fun z : unitAreaLocus A ↦ p • z) :=
        hcont_sl2.continuous_smul.comp (continuous_const.prodMk continuous_id)
      have hpre : MulAction.orbit upperParabolicSubgroup (y i) ⊆
          (fun z : unitAreaLocus A ↦ p • z) ⁻¹'
            closure (MulAction.orbit upperParabolicSubgroup (y i)) := by
        rintro _ ⟨q, rfl⟩
        exact subset_closure ⟨p * q, by dsimp only; exact mul_smul p q (y i)⟩
      exact closure_minimal hpre (isClosed_closure.preimage hcont_p) hxi
    have hcl_sub : closure (MulAction.orbit upperParabolicSubgroup x) ⊆
        closure (MulAction.orbit upperParabolicSubgroup (y i)) :=
      closure_minimal hsub_orb isClosed_closure
    rw [← hν_supp] at hcl_sub
    exact (hproper i).2 hcl_sub
  have hU_open : IsOpen ({x}ᶜ : Set (unitAreaLocus A)) := isClosed_singleton.isOpen_compl
  have hU_sub : (⋃ i : Fin k, closure (MulAction.orbit upperParabolicSubgroup (y i))) ⊆ {x}ᶜ :=
    fun z hz hzx ↦ hx_not_mem (hzx ▸ hz)
  obtain ⟨T₀, hT₀⟩ := hbound hU_open hU_sub
  refine ⟨T₀, fun T hT ↦ ?_⟩
  rw [Real.dist_eq]
  exact hT₀ x ⟨rfl, fun hx' ↦ hx' rfl⟩ T hT

/-! ### 2. Base cases and hypothesis-sharpness checks under standard Lean axioms -/

/-- **Constant-observable base case** (under standard Lean axioms): on any Abelian differential
stratum `(X, A)`, for any `x : unitAreaLocus A`, any `S₀ > 0`, any constant observable `c`, and
any Borel probability measure `ν`, the parabolic Følner orbit averages converge to
`∫ y, c ∂ν = c`. -/
theorem parabolicOrbitAverage_const_tendsto (g : ℕ) {m : ℕ} (κ : Fin m → ℕ)
    {X : Type*} [TopologicalSpace X] [T2Space X] [LocallyCompactSpace X]
    [SecondCountableTopology X] [MeasurableSpace X] [BorelSpace X]
    [ChartedSpace (PeriodSpace (abelianPeriodDim g m)) X]
    [MulAction SL(2, ℝ) X] [MulAction {r : ℝ // 0 < r} X]
    (A : X → ℝ) [hS : IsAbelianStratum g κ A] (x : unitAreaLocus A)
    {S₀ : ℝ} (hS₀ : 0 < S₀) (c : ℝ) (ν : Measure (unitAreaLocus A)) [IsProbabilityMeasure ν] :
    let _ : MulAction SL(2, ℝ) (unitAreaLocus A) :=
      unitAreaSpecialLinearAct A hS.periodManifold.area_sl2_invariant
    Tendsto
      (fun T : ℝ ↦ parabolicOrbitAverage x S₀ T (BoundedContinuousFunction.const _ c))
      atTop (𝓝 (∫ y, BoundedContinuousFunction.const (unitAreaLocus A) c y ∂ν)) := by
  let _ : MulAction SL(2, ℝ) (unitAreaLocus A) :=
    unitAreaSpecialLinearAct A hS.periodManifold.area_sl2_invariant
  have hint : ∫ y, BoundedContinuousFunction.const (unitAreaLocus A) c y ∂ν = c := by
    simp [Measure.real_def]
  rw [hint]
  refine tendsto_const_nhds.congr' ?_
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with T hT
  rw [parabolicOrbitAverage_def]
  exact (parabolicFolnerAverage_const (Measure.dirac x) hS₀.ne' hT.ne' c).symm

/-- **Uniform constant-observable base case** (under standard Lean axioms): for any subset `K`,
any `S₀ > 0`, any constant observable `c`, any `ε > 0`, and any Borel probability measure `ν`,
uniform parabolic equidistribution holds with `k = 0` exceptional submanifolds and `T₀ = 1`. -/
theorem uniformParabolicEquidistribution_const (g : ℕ) {m : ℕ} (κ : Fin m → ℕ)
    {X : Type*} [TopologicalSpace X] [T2Space X] [LocallyCompactSpace X]
    [SecondCountableTopology X] [MeasurableSpace X] [BorelSpace X]
    [ChartedSpace (PeriodSpace (abelianPeriodDim g m)) X]
    [MulAction SL(2, ℝ) X] [MulAction {r : ℝ // 0 < r} X]
    (A : X → ℝ) [hS : IsAbelianStratum g κ A] (K : Set (unitAreaLocus A))
    {S₀ : ℝ} (hS₀ : 0 < S₀) (c : ℝ) {ε : ℝ} (hε : 0 < ε)
    (ν : Measure (unitAreaLocus A)) [IsProbabilityMeasure ν] :
    let _ : MulAction SL(2, ℝ) (unitAreaLocus A) :=
      unitAreaSpecialLinearAct A hS.periodManifold.area_sl2_invariant
    ∃ (k : ℕ) (y : Fin k → unitAreaLocus A),
      (∀ i, closure (MulAction.orbit upperParabolicSubgroup (y i)) ⊂ ν.support) ∧
      ∀ {U : Set (unitAreaLocus A)}, IsOpen U →
        (⋃ i : Fin k, closure (MulAction.orbit upperParabolicSubgroup (y i))) ⊆ U →
        ∃ T₀ : ℝ, ∀ x ∈ K \ U, ∀ T : ℝ, T₀ ≤ T →
          |parabolicOrbitAverage x S₀ T (BoundedContinuousFunction.const _ c) -
            ∫ z, BoundedContinuousFunction.const (unitAreaLocus A) c z ∂ν| < ε := by
  let _ : MulAction SL(2, ℝ) (unitAreaLocus A) :=
    unitAreaSpecialLinearAct A hS.periodManifold.area_sl2_invariant
  refine ⟨0, Fin.elim0, fun i ↦ Fin.elim0 i, fun _ _ ↦ ⟨1, fun x _ T hT ↦ ?_⟩⟩
  have hTpos : 0 < T := lt_of_lt_of_le zero_lt_one hT
  have havg : parabolicOrbitAverage x S₀ T (BoundedContinuousFunction.const _ c) = c := by
    rw [parabolicOrbitAverage_def]
    exact parabolicFolnerAverage_const (Measure.dirac x) hS₀.ne' hTpos.ne' c
  have hint : ∫ z, BoundedContinuousFunction.const (unitAreaLocus A) c z ∂ν = c := by
    simp [Measure.real_def]
  rw [havg, hint, sub_self, abs_zero]
  exact hε

/-- **Sharpness of `IsAbelianStratum`** (under standard Lean axioms): on the non-compact
$2$-dimensional integral period manifold `TorusPeriodCone` (which satisfies every geometric and
topological axiom of `IsIntegralPeriodManifold` except finite-volume stratum quotients), for every
`S₀ > 0` no Borel probability measure on `unitAreaLocus torusConeArea` satisfies parabolic
equidistribution at `torusUnitBasePoint`. -/
theorem not_parabolicEquidistribution_torusPeriodCone {S₀ : ℝ} (hS₀ : 0 < S₀) :
    let _ : MulAction SL(2, ℝ) (unitAreaLocus torusConeArea) :=
      unitAreaSpecialLinearAct torusConeArea
        (IsIntegralPeriodManifold.area_sl2_invariant (d := 2) (A := torusConeArea))
    ¬ ∃ ν : Measure (unitAreaLocus torusConeArea),
      IsProbabilityMeasure ν ∧
      ∀ ψ : unitAreaLocus torusConeArea →ᵇ ℝ,
        Tendsto (fun T : ℝ ↦ parabolicOrbitAverage torusUnitBasePoint S₀ T ψ)
          atTop (𝓝 (∫ y, ψ y ∂ν)) := by
  let _ : MulAction SL(2, ℝ) (unitAreaLocus torusConeArea) :=
    unitAreaSpecialLinearAct torusConeArea
      (IsIntegralPeriodManifold.area_sl2_invariant (d := 2) (A := torusConeArea))
  dsimp only
  rintro ⟨ν, hprob, hequid⟩
  have hcoord_cont : Continuous (fun y : unitAreaLocus torusConeArea ↦ y.val.val.1 0) := by
    have h1 : Continuous (fun y : unitAreaLocus torusConeArea ↦ (y : TorusPeriodCone)) :=
      continuous_subtypeVal
    have h2 : Continuous (fun p : TorusPeriodCone ↦ (p : PeriodSpace 2)) := continuous_subtypeVal
    exact (continuous_apply 0).comp (continuous_fst.comp (h2.comp h1))
  have hden_pos : ∀ y : unitAreaLocus torusConeArea, 0 < 1 + (y.val.val.1 0) ^ 2 := fun y ↦ by
    positivity
  let ψ : unitAreaLocus torusConeArea →ᵇ ℝ :=
    BoundedContinuousFunction.mkOfBound
      ⟨fun y ↦ (1 + (y.val.val.1 0) ^ 2)⁻¹,
        (continuous_const.add (hcoord_cont.pow 2)).inv₀ fun y ↦ (hden_pos y).ne'⟩ 2
      fun y₁ y₂ ↦ by
        rw [Real.dist_eq]
        change |(1 + (y₁.val.val.1 0) ^ 2)⁻¹ - (1 + (y₂.val.val.1 0) ^ 2)⁻¹| ≤ 2
        have hy₁_pos : 0 < (1 + (y₁.val.val.1 0) ^ 2)⁻¹ := inv_pos.mpr (hden_pos y₁)
        have hy₂_pos : 0 < (1 + (y₂.val.val.1 0) ^ 2)⁻¹ := inv_pos.mpr (hden_pos y₂)
        have hy₁_le : (1 + (y₁.val.val.1 0) ^ 2)⁻¹ ≤ 1 :=
          inv_le_one_of_one_le₀ (by nlinarith [sq_nonneg (y₁.val.val.1 0)])
        have hy₂_le : (1 + (y₂.val.val.1 0) ^ 2)⁻¹ ≤ 1 :=
          inv_le_one_of_one_le₀ (by nlinarith [sq_nonneg (y₂.val.val.1 0)])
        exact abs_sub_le_iff.mpr ⟨by linarith, by linarith⟩
  have hψ_pos : ∀ y, 0 < ψ y := fun y ↦ inv_pos.mpr (hden_pos y)
  have hψ_eval : ∀ t s : ℝ,
      ψ ((sl2Geodesic t * sl2UpperHorocycle s) • torusUnitBasePoint) =
        (1 + (Real.exp t) ^ 2)⁻¹ := by
    intro t s
    change (1 + (((sl2Geodesic t * sl2UpperHorocycle s) • torusUnitBasePoint).val.val.1 0) ^ 2)⁻¹
        = _
    have h0 : ((sl2Geodesic t * sl2UpperHorocycle s) • torusUnitBasePoint).val.val.1 0 =
        Real.exp t :=
      by
      change ((sl2Geodesic t * sl2UpperHorocycle s).val 0 0) * 1 +
        ((sl2Geodesic t * sl2UpperHorocycle s).val 0 1) * 0 = Real.exp t
      simp [Matrix.mul_apply, Fin.sum_univ_two]
    rw [h0]
  have hψ_le : ∀ t : ℝ, (1 + (Real.exp t) ^ 2)⁻¹ ≤ Real.exp (-2 * t) := fun t ↦ by
    have hpos : 0 < Real.exp (2 * t) := Real.exp_pos (2 * t)
    have hsq : (Real.exp t) ^ 2 = Real.exp (2 * t) := by
      rw [sq, ← Real.exp_add]; congr 1; ring
    rw [hsq, show Real.exp (-2 * t) = (Real.exp (2 * t))⁻¹ by rw [← Real.exp_neg]; congr 1; ring]
    exact inv_anti₀ hpos (by linarith)
  have hzero : Tendsto (fun T : ℝ ↦ parabolicOrbitAverage torusUnitBasePoint S₀ T ψ)
      atTop (𝓝 0) := by
    refine squeeze_zero' ?_ ?_ tendsto_inv_atTop_zero
    · filter_upwards [eventually_gt_atTop (0 : ℝ)] with T hT
      rw [parabolicOrbitAverage_eq]
      refine mul_nonneg (inv_nonneg.mpr hT.le) ?_
      refine intervalIntegral.integral_nonneg hT.le fun t _ ↦ ?_
      refine mul_nonneg (inv_nonneg.mpr (by positivity)) ?_
      exact intervalIntegral.integral_nonneg (by linarith) fun s _ ↦ (hψ_pos _).le
    · filter_upwards [eventually_gt_atTop (0 : ℝ)] with T hT
      rw [parabolicOrbitAverage_eq]
      have hinner (t : ℝ) : (2 * S₀)⁻¹ * ∫ s in (-S₀)..S₀,
          ψ ((sl2Geodesic t * sl2UpperHorocycle s) • torusUnitBasePoint) =
            (1 + (Real.exp t) ^ 2)⁻¹ := by
        simp_rw [hψ_eval t]
        rw [intervalIntegral.integral_const, sub_neg_eq_add, smul_eq_mul, ← two_mul]
        have h2S : 2 * S₀ ≠ 0 := by positivity
        field_simp [h2S]
      simp_rw [hinner]
      have hcont : Continuous fun t : ℝ ↦ (1 + (Real.exp t) ^ 2)⁻¹ :=
        (continuous_const.add (Real.continuous_exp.pow 2)).inv₀
          fun t ↦ (add_pos_of_pos_of_nonneg zero_lt_one (sq_nonneg _)).ne'
      have hle_int : (∫ t in (0 : ℝ)..T, (1 + (Real.exp t) ^ 2)⁻¹) ≤
          ∫ t in (0 : ℝ)..T, Real.exp (-2 * t) :=
        intervalIntegral.integral_mono_on hT.le (hcont.intervalIntegrable 0 T)
          ((Real.continuous_exp.comp (continuous_const.mul continuous_id)).intervalIntegrable 0 T)
          fun t _ ↦ hψ_le t
      have hexp_int : (∫ t in (0 : ℝ)..T, Real.exp (-2 * t)) = (1 - Real.exp (-2 * T)) / 2 := by
        have hderiv : ∀ t ∈ uIcc (0 : ℝ) T,
            HasDerivAt (fun r : ℝ ↦ -(1 / 2 : ℝ) * Real.exp (-2 * r)) (Real.exp (-2 * t)) t := by
          intro t _
          have h1 : HasDerivAt (fun r : ℝ ↦ -2 * r) (-2 * 1) t :=
            (hasDerivAt_id t).const_mul (-2)
          have h2 := h1.exp.const_mul (-(1 / 2 : ℝ))
          convert h2 using 1
          ring
        rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv
          ((Real.continuous_exp.comp (continuous_const.mul continuous_id)).intervalIntegrable 0 T)]
        simp only [mul_zero, Real.exp_zero, mul_one]
        ring
      have hle1 : (∫ t in (0 : ℝ)..T, (1 + (Real.exp t) ^ 2)⁻¹) ≤ 1 := by
        linarith [hle_int, hexp_int, Real.exp_pos (-2 * T)]
      simpa using mul_le_mul_of_nonneg_left hle1 (inv_nonneg.mpr hT.le)
  have hint_zero : ∫ y, ψ y ∂ν = 0 := tendsto_nhds_unique (hequid ψ) hzero
  have hint_ae : (ψ : _ → ℝ) =ᵐ[ν] 0 :=
    (integral_eq_zero_iff_of_nonneg_ae (Eventually.of_forall fun y ↦ (hψ_pos y).le)
      (ψ.integrable ν)).mp hint_zero
  have hnull : ν univ = 0 :=
    measure_mono_null (fun y _ ↦ (hψ_pos y).ne') hint_ae
  exact absurd (hnull.symm.trans hprob.measure_univ) (by norm_num)

/-- **Sharpness of `0 < S₀`** (under standard Lean axioms): dropping positivity of the horocycle
averaging window (`S₀ = 0`) makes every parabolic orbit average identically zero, contradicting
convergence to `∫ y, 1 ∂ν = 1` for every Borel probability measure `ν`. -/
theorem not_parabolicEquidistribution_zero_window (g : ℕ) {m : ℕ} (κ : Fin m → ℕ)
    {X : Type*} [TopologicalSpace X] [T2Space X] [LocallyCompactSpace X]
    [SecondCountableTopology X] [MeasurableSpace X] [BorelSpace X]
    [ChartedSpace (PeriodSpace (abelianPeriodDim g m)) X]
    [MulAction SL(2, ℝ) X] [MulAction {r : ℝ // 0 < r} X]
    (A : X → ℝ) [hS : IsAbelianStratum g κ A] (x : unitAreaLocus A) :
    let _ : MulAction SL(2, ℝ) (unitAreaLocus A) :=
      unitAreaSpecialLinearAct A hS.periodManifold.area_sl2_invariant
    ¬ ∃ ν : Measure (unitAreaLocus A),
      IsProbabilityMeasure ν ∧
      ∀ ψ : unitAreaLocus A →ᵇ ℝ,
        Tendsto (fun T : ℝ ↦ parabolicOrbitAverage x 0 T ψ) atTop (𝓝 (∫ y, ψ y ∂ν)) := by
  let _ : MulAction SL(2, ℝ) (unitAreaLocus A) :=
    unitAreaSpecialLinearAct A hS.periodManifold.area_sl2_invariant
  dsimp only
  rintro ⟨ν, hprob, hequid⟩
  have hlim := hequid (BoundedContinuousFunction.const (unitAreaLocus A) (1 : ℝ))
  have hzero : (fun T : ℝ ↦ parabolicOrbitAverage x 0 T
      (BoundedContinuousFunction.const (unitAreaLocus A) (1 : ℝ))) = fun _ ↦ 0 := funext fun T ↦ by
    simp
  rw [hzero] at hlim
  have h01 : (0 : ℝ) = ∫ y, BoundedContinuousFunction.const (unitAreaLocus A) (1 : ℝ) y ∂ν :=
    tendsto_nhds_unique tendsto_const_nhds hlim
  simp [Measure.real_def] at h01

private def unitAreaTorusToCoset :
    UnitAreaTorusStratum → SL(2, ℝ) ⧸ specialLinearIntSubgroup 2 :=
  Quotient.lift
    (fun g : SL(2, ℝ) ↦ (QuotientGroup.mk g : SL(2, ℝ) ⧸ specialLinearIntSubgroup 2))
    fun g₁ g₂ h ↦ by
      rw [QuotientGroup.eq]
      obtain ⟨γ, hγ⟩ :=
        (TauCeti.Lie.mem_integralSL2Subgroup _).mp (QuotientGroup.leftRel_apply.mp h)
      exact (mem_specialLinearIntSubgroup_iff _).mpr ⟨γ, hγ⟩

private lemma continuous_unitAreaTorusToCoset : Continuous unitAreaTorusToCoset :=
  (QuotientGroup.isQuotientMap_mk TauCeti.Lie.integralSL2Subgroup).continuous_iff.mpr
    continuous_quot_mk

private def unitAreaTorusSystoleBCF : UnitAreaTorusStratum →ᵇ ℝ :=
  BoundedContinuousFunction.mkOfBound
    ⟨fun y ↦ cosetMinkowskiSystole (n := 2) (unitAreaTorusToCoset y),
      (continuous_cosetMinkowskiSystole 2).comp continuous_unitAreaTorusToCoset⟩ (Real.sqrt 2)
    fun y₁ y₂ ↦ by
      rw [Real.dist_eq]
      change |cosetMinkowskiSystole (n := 2) (unitAreaTorusToCoset y₁) -
        cosetMinkowskiSystole (n := 2) (unitAreaTorusToCoset y₂)| ≤ Real.sqrt 2
      have h1_pos : 0 < cosetMinkowskiSystole (n := 2) (unitAreaTorusToCoset y₁) :=
        cosetMinkowskiSystole_pos (unitAreaTorusToCoset y₁)
      have h2_pos : 0 < cosetMinkowskiSystole (n := 2) (unitAreaTorusToCoset y₂) :=
        cosetMinkowskiSystole_pos (unitAreaTorusToCoset y₂)
      have h1_le : cosetMinkowskiSystole (n := 2) (unitAreaTorusToCoset y₁) ≤ Real.sqrt 2 := by
        simpa using cosetMinkowskiSystole_le_sqrt (unitAreaTorusToCoset y₁)
      have h2_le : cosetMinkowskiSystole (n := 2) (unitAreaTorusToCoset y₂) ≤ Real.sqrt 2 := by
        simpa using cosetMinkowskiSystole_le_sqrt (unitAreaTorusToCoset y₂)
      exact abs_sub_le_iff.mpr ⟨by linarith, by linarith⟩

private lemma double_intervalIntegral_avg_le {F : ℝ → ℝ → ℝ} {S₀ T C : ℝ}
    (hS₀ : 0 < S₀) (hT : 0 < T)
    (hF : Continuous fun p : ℝ × ℝ ↦ F p.1 p.2)
    (hle : ∀ t ∈ Icc (0 : ℝ) T, ∀ s : ℝ, F t s ≤ C) :
    T⁻¹ * ∫ t in (0 : ℝ)..T, (2 * S₀)⁻¹ * ∫ s in (-S₀)..S₀, F t s ≤ C := by
  have h2S : 0 < 2 * S₀ := by positivity
  have hinner (t : ℝ) (ht : t ∈ Icc (0 : ℝ) T) :
      (2 * S₀)⁻¹ * ∫ s in (-S₀)..S₀, F t s ≤ C := by
    have hcont_s : Continuous (fun s : ℝ ↦ F t s) :=
      hF.comp ((continuous_const (y := t)).prodMk continuous_id)
    have hint_le : (∫ s in (-S₀)..S₀, F t s) ≤ ∫ _ in (-S₀)..S₀, C :=
      intervalIntegral.integral_mono_on (by linarith) (hcont_s.intervalIntegrable _ _)
        intervalIntegrable_const fun s _ ↦ hle t ht s
    have hconst : (∫ _ in (-S₀)..S₀, C) = (2 * S₀) * C := by
      rw [intervalIntegral.integral_const, sub_neg_eq_add, smul_eq_mul, ← two_mul]
    rw [hconst] at hint_le
    have hmul := mul_le_mul_of_nonneg_left hint_le (inv_nonneg.mpr h2S.le)
    rwa [inv_mul_cancel_left₀ h2S.ne'] at hmul
  have hcont_outer : Continuous fun t : ℝ ↦ (2 * S₀)⁻¹ * ∫ s in (-S₀)..S₀, F t s :=
    continuous_const.mul
      (intervalIntegral.continuous_parametric_intervalIntegral_of_continuous' hF (-S₀) S₀)
  have houter_le : (∫ t in (0 : ℝ)..T, (2 * S₀)⁻¹ * ∫ s in (-S₀)..S₀, F t s) ≤
      ∫ _ in (0 : ℝ)..T, C :=
    intervalIntegral.integral_mono_on hT.le (hcont_outer.intervalIntegrable _ _)
      intervalIntegrable_const fun t ht ↦ hinner t ht
  have hconst_outer : (∫ _ in (0 : ℝ)..T, C) = T * C := by
    rw [intervalIntegral.integral_const, sub_zero, smul_eq_mul]
  rw [hconst_outer] at houter_le
  have hmul := mul_le_mul_of_nonneg_left houter_le (inv_nonneg.mpr hT.le)
  rwa [inv_mul_cancel_left₀ hT.ne'] at hmul

private lemma parabolicOrbitAverage_le_const_unitAreaTorus
    (ψ : UnitAreaTorusStratum →ᵇ ℝ) {S₀ T R C : ℝ} (hS₀ : 0 < S₀) (hT : 0 < T)
    (hle : ∀ t ∈ Icc (0 : ℝ) T, ∀ s : ℝ,
      ψ ((sl2Geodesic t * sl2UpperHorocycle s) •
        (QuotientGroup.mk (sl2Geodesic (-R)) : UnitAreaTorusStratum)) ≤ C) :
    parabolicOrbitAverage (QuotientGroup.mk (sl2Geodesic (-R)) : UnitAreaTorusStratum) S₀ T ψ ≤
      C := by
  have _ : IsClosed (TauCeti.Lie.integralSL2Subgroup : Set SL(2, ℝ)) :=
    isClosed_integralSL2Subgroup
  have _ : T2Space UnitAreaTorusStratum := QuotientGroup.instT2Space
  have _ : BorelSpace UnitAreaTorusStratum := instBorelSpaceUnitAreaTorusStratum
  have _ : MeasurableSingletonClass UnitAreaTorusStratum := inferInstance
  rw [parabolicOrbitAverage_eq]
  have hact_mk : ∀ t s : ℝ,
      (sl2Geodesic t * sl2UpperHorocycle s) •
        (QuotientGroup.mk (sl2Geodesic (-R)) : UnitAreaTorusStratum) =
      QuotientGroup.mk (sl2Geodesic t * sl2UpperHorocycle s * sl2Geodesic (-R)) := fun t s ↦ by
    simp [mul_assoc]
  have hcont : Continuous fun p : ℝ × ℝ ↦
      ψ (QuotientGroup.mk (sl2Geodesic p.1 * sl2UpperHorocycle p.2 * sl2Geodesic (-R))) :=
    ψ.continuous.comp (continuous_quot_mk.comp
      (((continuous_sl2Geodesic.comp continuous_fst).mul
        (continuous_sl2UpperHorocycle.comp continuous_snd)).mul continuous_const))
  simp_rw [hact_mk]
  exact double_intervalIntegral_avg_le hS₀ hT hcont fun t ht s ↦ by
    rw [← hact_mk t s]
    exact hle t ht s

/-- **Sharpness of `IsCompact K`** (under standard Lean axioms): on the genus-$1$ unit-area torus
stratum `UnitAreaTorusStratum` (where every parabolic orbit is dense and no proper orbit closures
exist), for every `S₀ > 0` and every Borel probability measure `ν`, uniform parabolic
equidistribution fails over the non-compact set `K = Set.univ`. -/
theorem not_uniformParabolicEquidistribution_noncompact {S₀ : ℝ} (hS₀ : 0 < S₀)
    (ν : Measure UnitAreaTorusStratum) [IsProbabilityMeasure ν] :
    ∃ (ψ : UnitAreaTorusStratum →ᵇ ℝ) (ε : ℝ), 0 < ε ∧
      ∀ T₀ : ℝ, ∃ x : UnitAreaTorusStratum, ∃ T : ℝ, T₀ ≤ T ∧
        ε ≤ |parabolicOrbitAverage x S₀ T ψ - ∫ z, ψ z ∂ν| := by
  have _ : BorelSpace UnitAreaTorusStratum := instBorelSpaceUnitAreaTorusStratum
  have hψ_pos : ∀ y : UnitAreaTorusStratum, 0 < unitAreaTorusSystoleBCF y :=
    fun y ↦ cosetMinkowskiSystole_pos (unitAreaTorusToCoset y)
  have hint_pos : 0 < ∫ z, unitAreaTorusSystoleBCF z ∂ν := by
    have hnonneg : 0 ≤ ∫ z, unitAreaTorusSystoleBCF z ∂ν :=
      integral_nonneg fun z ↦ (hψ_pos z).le
    refine lt_of_le_of_ne hnonneg fun h0 ↦ ?_
    have hae : (unitAreaTorusSystoleBCF : _ → ℝ) =ᵐ[ν] 0 :=
      (integral_eq_zero_iff_of_nonneg_ae (Eventually.of_forall fun z ↦ (hψ_pos z).le)
        (unitAreaTorusSystoleBCF.integrable ν)).mp h0.symm
    have hnull : ν univ = 0 := measure_mono_null (fun z _ ↦ (hψ_pos z).ne') hae
    exact absurd (hnull.symm.trans measure_univ) (by norm_num)
  refine ⟨unitAreaTorusSystoleBCF, (∫ z, unitAreaTorusSystoleBCF z ∂ν) / 2,
    half_pos hint_pos, fun T₀ ↦ ?_⟩
  let T : ℝ := max T₀ 1
  have hT_ge : T₀ ≤ T := le_max_left T₀ 1
  have hT_pos : 0 < T := lt_of_lt_of_le zero_lt_one (le_max_right T₀ 1)
  let R : ℝ := T - Real.log ((∫ z, unitAreaTorusSystoleBCF z ∂ν) / 4)
  have hexp_eq : Real.exp (T - R) = (∫ z, unitAreaTorusSystoleBCF z ∂ν) / 4 := by
    have hsub : T - R = Real.log ((∫ z, unitAreaTorusSystoleBCF z ∂ν) / 4) := by simp [R]
    rw [hsub, Real.exp_log (by linarith)]
  refine ⟨QuotientGroup.mk (sl2Geodesic (-R)), T, hT_ge, ?_⟩
  have hsys_le : ∀ t ∈ Icc (0 : ℝ) T, ∀ s : ℝ,
      unitAreaTorusSystoleBCF ((sl2Geodesic t * sl2UpperHorocycle s) •
        (QuotientGroup.mk (sl2Geodesic (-R)) : UnitAreaTorusStratum)) ≤ Real.exp (T - R) := by
    intro t ht s
    let g : SL(2, ℝ) := sl2Geodesic t * sl2UpperHorocycle s * sl2Geodesic (-R)
    have hact : (sl2Geodesic t * sl2UpperHorocycle s) •
        (QuotientGroup.mk (sl2Geodesic (-R)) : UnitAreaTorusStratum) = QuotientGroup.mk g := by
      simp [g, mul_assoc]
    rw [hact]
    change cosetMinkowskiSystole (n := 2) (QuotientGroup.mk g) ≤ _
    rw [cosetMinkowskiSystole_mk]
    let z0 : Fin 2 → ℤ := ![1, 0]
    let v : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 (g.val.mulVec (fun k ↦ (z0 k : ℝ)))
    have hv_mem : v ∈ unimodularLatticeOfMatrix g := mem_unimodularLatticeOfMatrix_iff.mpr ⟨z0, rfl⟩
    have hv_val : v = WithLp.toLp 2 ![Real.exp (t - R), 0] := by
      ext i
      fin_cases i
      · simp [v, g, z0, Matrix.mulVec, dotProduct, Fin.sum_univ_two, Matrix.mul_apply,
          ← Real.exp_add, sub_eq_add_neg]
      · simp [v, g, z0, Matrix.mulVec, dotProduct, Fin.sum_univ_two, Matrix.mul_apply]
    have hv_ne : v ≠ 0 := by
      intro h0
      have h0' := congrArg (fun u : EuclideanSpace ℝ (Fin 2) ↦ u.ofLp 0) (hv_val.symm.trans h0)
      simp only [Matrix.cons_val_zero, PiLp.zero_apply] at h0'
      exact (Real.exp_pos (t - R)).ne' h0'
    have hv_norm : ‖v‖ = Real.exp (t - R) := by
      rw [hv_val, EuclideanSpace.norm_eq]
      simp [Fin.sum_univ_two, Real.sqrt_sq (Real.exp_pos (t - R)).le]
    calc minkowskiSystole (unimodularLatticeOfMatrix g : Set (EuclideanSpace ℝ (Fin 2)))
        ≤ ‖v‖ := minkowskiSystole_le_norm hv_mem hv_ne
      _ = Real.exp (t - R) := hv_norm
      _ ≤ Real.exp (T - R) := Real.exp_le_exp.mpr (by linarith [ht.2])
  have havg_le := parabolicOrbitAverage_le_const_unitAreaTorus unitAreaTorusSystoleBCF
    hS₀ hT_pos hsys_le
  rw [hexp_eq] at havg_le
  have hneg : parabolicOrbitAverage (QuotientGroup.mk (sl2Geodesic (-R)) : UnitAreaTorusStratum)
      S₀ T unitAreaTorusSystoleBCF - ∫ z, unitAreaTorusSystoleBCF z ∂ν ≤
      -(∫ z, unitAreaTorusSystoleBCF z ∂ν) / 2 := by linarith
  rw [abs_of_nonpos (by linarith)]
  linarith

end PaperLib.Dynamics
end
