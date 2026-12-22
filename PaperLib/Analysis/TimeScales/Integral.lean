module

public import PaperLib.Analysis.TimeScales.Basic
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Integral.IntegrableOn
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Mathlib.MeasureTheory.Measure.Haar.OfBasis

import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.MeasureTheory.Measure.Dirac.Basic
import Mathlib.MeasureTheory.Integral.Bochner.SumMeasure

/-!
# Dynamic Delta, Nabla, and Diamond-Alpha Integrals on Time Scales

Foundational development of Lebesgue $\Delta$-, $\nabla$-, and $\diamond_\alpha$-integration on an
arbitrary time scale `𝕋 : TimeScale`:
1. **Measures & integrals**: `TimeScale.deltaMeasure`, `TimeScale.nablaMeasure`,
   `TimeScale.DeltaIntegrableOn`, `TimeScale.NablaIntegrableOn`,
   `TimeScale.DiamondAlphaIntegrableOn`, `TimeScale.deltaIntegral`, `TimeScale.nablaIntegral`,
   and `TimeScale.diamondAlphaIntegral`.
2. **Interval measures & finite-measure structure**: exact identities
   `𝕋.deltaMeasure (𝕋.Ico a b) = ENNReal.ofReal (b - a)` and
   `𝕋.nablaMeasure (𝕋.Ioc a b) = ENNReal.ofReal (b - a)` for `a, b ∈ 𝕋`, yielding
   `IsFiniteMeasure` on bounded time-scale intervals and integrability of continuous functions.
3. **Linearity, monotonicity & constant evaluation**: additive, scalar, congruence, nonnegativity,
   monotonicity, and constant-function integration properties for `α ∈ Set.Icc 0 1`.
4. **Canonical time-scale specializations**: explicit reductions to Lebesgue interval integrals on
   `TimeScale.real`, finite forward/backward sums on `TimeScale.int`, and Jackson $q$-integrals on
   `TimeScale.quantum q hq`.

## Main declarations

`TimeScale.deltaMeasure`, `TimeScale.nablaMeasure`, `TimeScale.DeltaIntegrableOn`,
`TimeScale.NablaIntegrableOn`, `TimeScale.DiamondAlphaIntegrableOn`, `TimeScale.deltaIntegral`,
`TimeScale.nablaIntegral`, `TimeScale.diamondAlphaIntegral`, `TimeScale.deltaMeasure_Ico_eq`,
`TimeScale.nablaMeasure_Ioc_eq`, `TimeScale.diamondAlphaIntegral_const`,
`TimeScale.continuousOn_diamondAlphaIntegrableOn`, `TimeScale.diamondAlphaIntegral_add`,
`TimeScale.diamondAlphaIntegral_sub`, `TimeScale.diamondAlphaIntegral_const_mul`,
`TimeScale.diamondAlphaIntegral_nonneg`, `TimeScale.diamondAlphaIntegral_mono`,
`TimeScale.diamondAlphaIntegral_real_eq`, `TimeScale.diamondAlphaIntegral_int_eq`,
`TimeScale.diamondAlphaIntegral_quantum_eq`.

## References

* Nimai Sarkar, Gobinda Ghosh, *Kernel-Type Fractional Extensions of Reverse Callebaut, Rogers
  Hölder and Cauchy Schwarz Inequalities on Time Scales*, arXiv:2607.22670 (2026) (source
  licensed under CC BY 4.0).
-/

public section

open Filter MeasureTheory Set
open scoped Topology ENNReal

namespace TimeScale

/-! ### 1. Delta, Nabla, and Diamond-Alpha Measures and Integrals -/

section Definitions

/-- The Lebesgue $\Delta$-measure on `𝕋`, given by restricting Lebesgue measure to `𝕋` and
placing point masses `𝕋.mu t` at all right-scattered points `t ∈ 𝕋.rightScatteredSet`. -/
@[expose] noncomputable def deltaMeasure (𝕋 : TimeScale) : Measure ℝ :=
  volume.restrict (𝕋 : Set ℝ) +
    Measure.sum (fun t : 𝕋.rightScatteredSet ↦ ENNReal.ofReal (𝕋.mu t.val) • Measure.dirac t.val)

/-- The Lebesgue $\nabla$-measure on `𝕋`, given by restricting Lebesgue measure to `𝕋` and
placing point masses `𝕋.nu t` at all left-scattered points `t ∈ 𝕋.leftScatteredSet`. -/
@[expose] noncomputable def nablaMeasure (𝕋 : TimeScale) : Measure ℝ :=
  volume.restrict (𝕋 : Set ℝ) +
    Measure.sum (fun t : 𝕋.leftScatteredSet ↦ ENNReal.ofReal (𝕋.nu t.val) • Measure.dirac t.val)

/-- Definitional expansion of `TimeScale.deltaMeasure`. -/
theorem deltaMeasure_def (𝕋 : TimeScale) :
    𝕋.deltaMeasure = volume.restrict (𝕋 : Set ℝ) +
      Measure.sum (fun t : 𝕋.rightScatteredSet ↦ ENNReal.ofReal
          (𝕋.mu t.val) • Measure.dirac t.val) :=
  rfl

/-- Definitional expansion of `TimeScale.nablaMeasure`. -/
theorem nablaMeasure_def (𝕋 : TimeScale) :
    𝕋.nablaMeasure = volume.restrict (𝕋 : Set ℝ) +
      Measure.sum (fun t : 𝕋.leftScatteredSet ↦ ENNReal.ofReal
          (𝕋.nu t.val) • Measure.dirac t.val) :=
  rfl

/-- `f : ℝ → ℝ` is $\Delta$-integrable on `[a, b]_𝕋` when it is integrable on `𝕋.Ico a b` with
respect to `𝕋.deltaMeasure`. -/
@[expose] def DeltaIntegrableOn (𝕋 : TimeScale) (a b : ℝ) (f : ℝ → ℝ) : Prop :=
  IntegrableOn f (𝕋.Ico a b) 𝕋.deltaMeasure

/-- `f : ℝ → ℝ` is $\nabla$-integrable on `[a, b]_𝕋` when it is integrable on `𝕋.Ioc a b` with
respect to `𝕋.nablaMeasure`. -/
@[expose] def NablaIntegrableOn (𝕋 : TimeScale) (a b : ℝ) (f : ℝ → ℝ) : Prop :=
  IntegrableOn f (𝕋.Ioc a b) 𝕋.nablaMeasure

/-- `f : ℝ → ℝ` is $\diamond_\alpha$-integrable on `[a, b]_𝕋` when it is both $\Delta$-integrable
and $\nabla$-integrable on `[a, b]_𝕋`. -/
@[expose] def DiamondAlphaIntegrableOn (𝕋 : TimeScale) (a b : ℝ) (f : ℝ → ℝ) : Prop :=
  𝕋.DeltaIntegrableOn a b f ∧ 𝕋.NablaIntegrableOn a b f

/-- Definitional expansion of `TimeScale.DeltaIntegrableOn`. -/
theorem deltaIntegrableOn_def (𝕋 : TimeScale) (a b : ℝ) (f : ℝ → ℝ) :
    𝕋.DeltaIntegrableOn a b f = IntegrableOn f (𝕋.Ico a b) 𝕋.deltaMeasure := rfl

/-- Definitional expansion of `TimeScale.NablaIntegrableOn`. -/
theorem nablaIntegrableOn_def (𝕋 : TimeScale) (a b : ℝ) (f : ℝ → ℝ) :
    𝕋.NablaIntegrableOn a b f = IntegrableOn f (𝕋.Ioc a b) 𝕋.nablaMeasure := rfl

/-- Definitional expansion of `TimeScale.DiamondAlphaIntegrableOn`. -/
theorem diamondAlphaIntegrableOn_def (𝕋 : TimeScale) (a b : ℝ) (f : ℝ → ℝ) :
    𝕋.DiamondAlphaIntegrableOn a b f =
      (𝕋.DeltaIntegrableOn a b f ∧ 𝕋.NablaIntegrableOn a b f) := rfl

/-- The $\Delta$-integral
$\int_a^b f(s)\,\Delta s = \int_{[a, b) \cap \mathbb{T}} f\,d\mu_\Delta$. -/
@[expose] noncomputable def deltaIntegral (𝕋 : TimeScale) (a b : ℝ) (f : ℝ → ℝ) : ℝ :=
  ∫ s in 𝕋.Ico a b, f s ∂𝕋.deltaMeasure

/-- The $\nabla$-integral
$\int_a^b f(s)\,\nabla s = \int_{(a, b] \cap \mathbb{T}} f\,d\mu_\nabla$. -/
@[expose] noncomputable def nablaIntegral (𝕋 : TimeScale) (a b : ℝ) (f : ℝ → ℝ) : ℝ :=
  ∫ s in 𝕋.Ioc a b, f s ∂𝕋.nablaMeasure

/-- The diamond-$\alpha$ integral
$\int_a^b f(s)\,\diamond_\alpha s = \alpha \int_a^b f(s)\,\Delta s +
(1 - \alpha) \int_a^b f(s)\,\nabla s$. -/
@[expose] noncomputable def diamondAlphaIntegral (𝕋 : TimeScale) (α a b : ℝ) (f : ℝ → ℝ) : ℝ :=
  α * 𝕋.deltaIntegral a b f + (1 - α) * 𝕋.nablaIntegral a b f

/-- Definitional expansion of `TimeScale.deltaIntegral`. -/
theorem deltaIntegral_def (𝕋 : TimeScale) (a b : ℝ) (f : ℝ → ℝ) :
    𝕋.deltaIntegral a b f = ∫ s in 𝕋.Ico a b, f s ∂𝕋.deltaMeasure := rfl

/-- Definitional expansion of `TimeScale.nablaIntegral`. -/
theorem nablaIntegral_def (𝕋 : TimeScale) (a b : ℝ) (f : ℝ → ℝ) :
    𝕋.nablaIntegral a b f = ∫ s in 𝕋.Ioc a b, f s ∂𝕋.nablaMeasure := rfl

/-- Definitional expansion of `TimeScale.diamondAlphaIntegral`. -/
theorem diamondAlphaIntegral_def (𝕋 : TimeScale) (α a b : ℝ) (f : ℝ → ℝ) :
    𝕋.diamondAlphaIntegral α a b f =
      α * 𝕋.deltaIntegral a b f + (1 - α) * 𝕋.nablaIntegral a b f := rfl

/-- At `α = 1`, `TimeScale.diamondAlphaIntegral` reduces to `TimeScale.deltaIntegral`. -/
@[simp, grind =]
theorem diamondAlphaIntegral_one (𝕋 : TimeScale) (a b : ℝ) (f : ℝ → ℝ) :
    𝕋.diamondAlphaIntegral 1 a b f = 𝕋.deltaIntegral a b f := by
  rw [diamondAlphaIntegral_def]
  ring

/-- At `α = 0`, `TimeScale.diamondAlphaIntegral` reduces to `TimeScale.nablaIntegral`. -/
@[simp, grind =]
theorem diamondAlphaIntegral_zero (𝕋 : TimeScale) (a b : ℝ) (f : ℝ → ℝ) :
    𝕋.diamondAlphaIntegral 0 a b f = 𝕋.nablaIntegral a b f := by
  rw [diamondAlphaIntegral_def]
  ring

end Definitions

/-! ### 2. Interval Measures, Finite Measure Structure, and Continuous Integrability -/

section IntervalMeasures

private lemma Ico_subset_Icc_ts (𝕋 : TimeScale) (a b : ℝ) : 𝕋.Ico a b ⊆ 𝕋.Icc a b :=
  fun _ hx ↦ mem_Icc.mpr ⟨(mem_Ico.mp hx).1, (mem_Ico.mp hx).2.1.le, (mem_Ico.mp hx).2.2⟩

private lemma Ioc_subset_Icc_ts (𝕋 : TimeScale) (a b : ℝ) : 𝕋.Ioc a b ⊆ 𝕋.Icc a b :=
  fun _ hx ↦ mem_Icc.mpr ⟨(mem_Ioc.mp hx).1.le, (mem_Ioc.mp hx).2.1, (mem_Ioc.mp hx).2.2⟩

private lemma tsum_indicator_rightScattered (𝕋 : TimeScale) (s : Set ℝ) :
    (∑' t : 𝕋.rightScatteredSet,
      ENNReal.ofReal (𝕋.mu t.val) * Measure.dirac t.val s) =
      ∑' t : ↥(𝕋.rightScatteredSet ∩ s), ENNReal.ofReal (𝕋.mu t.val) := by
  classical
  have h1 : (∑' t : 𝕋.rightScatteredSet,
      ENNReal.ofReal (𝕋.mu t.val) * Measure.dirac t.val s) =
      ∑' t : 𝕋.rightScatteredSet,
        ({t : 𝕋.rightScatteredSet | t.val ∈ s}.indicator
          (fun t ↦ ENNReal.ofReal (𝕋.mu t.val))) t := by
    refine tsum_congr fun t ↦ ?_
    by_cases ht : t.val ∈ s <;> simp [Measure.dirac_apply, ht]
  have hsub := tsum_subtype {t : 𝕋.rightScatteredSet | t.val ∈ s}
    (fun t : 𝕋.rightScatteredSet ↦ ENNReal.ofReal (𝕋.mu t.val))
  rw [h1, ← hsub]
  let e : {t : 𝕋.rightScatteredSet | t.val ∈ s} ≃ ↥(𝕋.rightScatteredSet ∩ s) :=
    { toFun := fun t ↦ ⟨t.val.val, ⟨t.val.property, t.property⟩⟩
      invFun := fun t ↦ ⟨⟨t.val, t.property.1⟩, t.property.2⟩
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl }
  exact e.tsum_eq fun t ↦ ENNReal.ofReal (𝕋.mu t.val)

private lemma tsum_indicator_leftScattered (𝕋 : TimeScale) (s : Set ℝ) :
    (∑' t : 𝕋.leftScatteredSet,
      ENNReal.ofReal (𝕋.nu t.val) * Measure.dirac t.val s) =
      ∑' t : ↥(𝕋.leftScatteredSet ∩ s), ENNReal.ofReal (𝕋.nu t.val) := by
  classical
  have h1 : (∑' t : 𝕋.leftScatteredSet,
      ENNReal.ofReal (𝕋.nu t.val) * Measure.dirac t.val s) =
      ∑' t : 𝕋.leftScatteredSet,
        ({t : 𝕋.leftScatteredSet | t.val ∈ s}.indicator
          (fun t ↦ ENNReal.ofReal (𝕋.nu t.val))) t := by
    refine tsum_congr fun t ↦ ?_
    by_cases ht : t.val ∈ s <;> simp [Measure.dirac_apply, ht]
  have hsub := tsum_subtype {t : 𝕋.leftScatteredSet | t.val ∈ s}
    (fun t : 𝕋.leftScatteredSet ↦ ENNReal.ofReal (𝕋.nu t.val))
  rw [h1, ← hsub]
  let e : {t : 𝕋.leftScatteredSet | t.val ∈ s} ≃ ↥(𝕋.leftScatteredSet ∩ s) :=
    { toFun := fun t ↦ ⟨t.val.val, ⟨t.val.property, t.property⟩⟩
      invFun := fun t ↦ ⟨⟨t.val, t.property.1⟩, t.property.2⟩
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl }
  exact e.tsum_eq fun t ↦ ENNReal.ofReal (𝕋.nu t.val)

/-- For `a, b ∈ 𝕋`, the $\Delta$-measure of `𝕋.Ico a b` equals `ENNReal.ofReal (b - a)`. -/
theorem deltaMeasure_Ico_eq {𝕋 : TimeScale} {a b : ℝ} (ha : a ∈ 𝕋) (hb : b ∈ 𝕋) :
    𝕋.deltaMeasure (𝕋.Ico a b) = ENNReal.ofReal (b - a) := by
  rw [deltaMeasure_def, add_apply, Measure.restrict_apply (𝕋.measurableSet_Ico a b),
    Measure.sum_apply_of_countable]
  have h_inter : 𝕋.Ico a b ∩ (𝕋 : Set ℝ) = Set.Ico a b ∩ (𝕋 : Set ℝ) := by
    rw [Ico_def, Set.inter_assoc, Set.inter_self]
  have h_sum : (∑' t : 𝕋.rightScatteredSet,
      (ENNReal.ofReal (𝕋.mu t.val) • Measure.dirac t.val) (𝕋.Ico a b)) =
      volume (Set.Ico a b \ (𝕋 : Set ℝ)) := by
    simp only [smul_apply, smul_eq_mul]
    rw [tsum_indicator_rightScattered]
    have h_sub_eq : 𝕋.rightScatteredSet ∩ 𝕋.Ico a b = 𝕋.rightScatteredSet ∩ Set.Ico a b := by
      ext t
      simp only [Set.mem_inter_iff, mem_rightScatteredSet_iff, isRightScattered_iff, mem_Ico,
        Set.mem_Ico]
      tauto
    rw [h_sub_eq, 𝕋.Ico_diff_carrier_eq_biUnion ha hb]
    have h_cnt : (𝕋.rightScatteredSet ∩ Set.Ico a b).Countable :=
      𝕋.countable_rightScatteredSet.mono Set.inter_subset_left
    have h_disj : (𝕋.rightScatteredSet ∩ Set.Ico a b).PairwiseDisjoint
        (fun t ↦ Set.Ioo t (𝕋.sigma t)) :=
      𝕋.pairwiseDisjoint_Ioo_sigma.subset Set.inter_subset_left
    rw [measure_biUnion h_cnt h_disj (fun _ _ ↦ _root_.measurableSet_Ioo)]
    refine tsum_congr fun t ↦ ?_
    rw [Real.volume_Ioo, mu_def]
  rw [h_inter, h_sum, add_comm, measure_sdiff_add_inter _ 𝕋.measurableSet, Real.volume_Ico]

/-- For `a, b ∈ 𝕋`, the $\nabla$-measure of `𝕋.Ioc a b` equals `ENNReal.ofReal (b - a)`. -/
theorem nablaMeasure_Ioc_eq {𝕋 : TimeScale} {a b : ℝ} (ha : a ∈ 𝕋) (hb : b ∈ 𝕋) :
    𝕋.nablaMeasure (𝕋.Ioc a b) = ENNReal.ofReal (b - a) := by
  rw [nablaMeasure_def, add_apply, Measure.restrict_apply (𝕋.measurableSet_Ioc a b),
    Measure.sum_apply_of_countable]
  have h_inter : 𝕋.Ioc a b ∩ (𝕋 : Set ℝ) = Set.Ioc a b ∩ (𝕋 : Set ℝ) := by
    rw [Ioc_def, Set.inter_assoc, Set.inter_self]
  have h_sum : (∑' t : 𝕋.leftScatteredSet,
      (ENNReal.ofReal (𝕋.nu t.val) • Measure.dirac t.val) (𝕋.Ioc a b)) =
      volume (Set.Ioc a b \ (𝕋 : Set ℝ)) := by
    simp only [smul_apply, smul_eq_mul]
    rw [tsum_indicator_leftScattered]
    have h_sub_eq : 𝕋.leftScatteredSet ∩ 𝕋.Ioc a b = 𝕋.leftScatteredSet ∩ Set.Ioc a b := by
      ext t
      simp only [Set.mem_inter_iff, mem_leftScatteredSet_iff, isLeftScattered_iff, mem_Ioc,
        Set.mem_Ioc]
      tauto
    rw [h_sub_eq, 𝕋.Ioc_diff_carrier_eq_biUnion ha hb]
    have h_cnt : (𝕋.leftScatteredSet ∩ Set.Ioc a b).Countable :=
      𝕋.countable_leftScatteredSet.mono Set.inter_subset_left
    have h_disj : (𝕋.leftScatteredSet ∩ Set.Ioc a b).PairwiseDisjoint
        (fun t ↦ Set.Ioo (𝕋.rho t) t) :=
      𝕋.pairwiseDisjoint_Ioo_rho.subset Set.inter_subset_left
    rw [measure_biUnion h_cnt h_disj (fun _ _ ↦ _root_.measurableSet_Ioo)]
    refine tsum_congr fun t ↦ ?_
    rw [Real.volume_Ioo, nu_def]
  rw [h_inter, h_sum, add_comm, measure_sdiff_add_inter _ 𝕋.measurableSet, Real.volume_Ioc]

/-- Restriction of `𝕋.deltaMeasure` to `𝕋.Ico a b` is a finite measure when `a, b ∈ 𝕋`. -/
theorem isFiniteMeasure_deltaMeasure_restrict_Ico {𝕋 : TimeScale} {a b : ℝ}
    (ha : a ∈ 𝕋) (hb : b ∈ 𝕋) :
    IsFiniteMeasure (𝕋.deltaMeasure.restrict (𝕋.Ico a b)) := by
  refine ⟨?_⟩
  rw [Measure.restrict_apply_univ, deltaMeasure_Ico_eq ha hb]
  exact ENNReal.ofReal_lt_top

/-- Restriction of `𝕋.nablaMeasure` to `𝕋.Ioc a b` is a finite measure when `a, b ∈ 𝕋`. -/
theorem isFiniteMeasure_nablaMeasure_restrict_Ioc {𝕋 : TimeScale} {a b : ℝ}
    (ha : a ∈ 𝕋) (hb : b ∈ 𝕋) :
    IsFiniteMeasure (𝕋.nablaMeasure.restrict (𝕋.Ioc a b)) := by
  refine ⟨?_⟩
  rw [Measure.restrict_apply_univ, nablaMeasure_Ioc_eq ha hb]
  exact ENNReal.ofReal_lt_top

/-- Every function continuous on `𝕋.Icc a b` is $\Delta$-integrable on `[a, b]_𝕋` when
`a, b ∈ 𝕋`. -/
theorem continuousOn_deltaIntegrableOn {𝕋 : TimeScale} {a b : ℝ} (ha : a ∈ 𝕋) (hb : b ∈ 𝕋)
    {f : ℝ → ℝ} (hf : ContinuousOn f (𝕋.Icc a b)) :
    𝕋.DeltaIntegrableOn a b f := by
  rw [deltaIntegrableOn_def, IntegrableOn]
  have hfin : IsFiniteMeasure (𝕋.deltaMeasure.restrict (𝕋.Ico a b)) :=
    isFiniteMeasure_deltaMeasure_restrict_Ico ha hb
  obtain ⟨C, hC⟩ := (𝕋.isCompact_Icc a b).exists_bound_of_continuousOn hf
  exact Integrable.of_bound
    ((hf.mono (Ico_subset_Icc_ts 𝕋 a b)).aestronglyMeasurable (𝕋.measurableSet_Ico a b)) C
    (ae_restrict_of_forall_mem (𝕋.measurableSet_Ico a b) fun x hx ↦
      hC x (Ico_subset_Icc_ts 𝕋 a b hx))

/-- Every function continuous on `𝕋.Icc a b` is $\nabla$-integrable on `[a, b]_𝕋` when
`a, b ∈ 𝕋`. -/
theorem continuousOn_nablaIntegrableOn {𝕋 : TimeScale} {a b : ℝ} (ha : a ∈ 𝕋) (hb : b ∈ 𝕋)
    {f : ℝ → ℝ} (hf : ContinuousOn f (𝕋.Icc a b)) :
    𝕋.NablaIntegrableOn a b f := by
  rw [nablaIntegrableOn_def, IntegrableOn]
  have hfin : IsFiniteMeasure (𝕋.nablaMeasure.restrict (𝕋.Ioc a b)) :=
    isFiniteMeasure_nablaMeasure_restrict_Ioc ha hb
  obtain ⟨C, hC⟩ := (𝕋.isCompact_Icc a b).exists_bound_of_continuousOn hf
  exact Integrable.of_bound
    ((hf.mono (Ioc_subset_Icc_ts 𝕋 a b)).aestronglyMeasurable (𝕋.measurableSet_Ioc a b)) C
    (ae_restrict_of_forall_mem (𝕋.measurableSet_Ioc a b) fun x hx ↦
      hC x (Ioc_subset_Icc_ts 𝕋 a b hx))

/-- Every function continuous on `𝕋.Icc a b` is $\diamond_\alpha$-integrable on `[a, b]_𝕋` when
`a, b ∈ 𝕋`. -/
theorem continuousOn_diamondAlphaIntegrableOn {𝕋 : TimeScale} {a b : ℝ} (ha : a ∈ 𝕋) (hb : b ∈ 𝕋)
    {f : ℝ → ℝ} (hf : ContinuousOn f (𝕋.Icc a b)) :
    𝕋.DiamondAlphaIntegrableOn a b f :=
  ⟨continuousOn_deltaIntegrableOn ha hb hf, continuousOn_nablaIntegrableOn ha hb hf⟩

end IntervalMeasures

/-! ### 3. Integrability Closure, Linearity, Monotonicity, and Constants -/

section LinearityAndOrder

/-- Addition closure for `TimeScale.DiamondAlphaIntegrableOn`. -/
theorem DiamondAlphaIntegrableOn.add {𝕋 : TimeScale} {a b : ℝ} {f g : ℝ → ℝ}
    (hf : 𝕋.DiamondAlphaIntegrableOn a b f) (hg : 𝕋.DiamondAlphaIntegrableOn a b g) :
    𝕋.DiamondAlphaIntegrableOn a b (fun s ↦ f s + g s) :=
  ⟨hf.1.add hg.1, hf.2.add hg.2⟩

/-- Subtraction closure for `TimeScale.DiamondAlphaIntegrableOn`. -/
theorem DiamondAlphaIntegrableOn.sub {𝕋 : TimeScale} {a b : ℝ} {f g : ℝ → ℝ}
    (hf : 𝕋.DiamondAlphaIntegrableOn a b f) (hg : 𝕋.DiamondAlphaIntegrableOn a b g) :
    𝕋.DiamondAlphaIntegrableOn a b (fun s ↦ f s - g s) :=
  ⟨hf.1.sub hg.1, hf.2.sub hg.2⟩

/-- Left scalar multiplication closure for `TimeScale.DiamondAlphaIntegrableOn`. -/
theorem DiamondAlphaIntegrableOn.const_mul {𝕋 : TimeScale} {a b : ℝ} {f : ℝ → ℝ}
    (hf : 𝕋.DiamondAlphaIntegrableOn a b f) (c : ℝ) :
    𝕋.DiamondAlphaIntegrableOn a b (fun s ↦ c * f s) :=
  ⟨hf.1.const_mul c, hf.2.const_mul c⟩

/-- Right scalar multiplication closure for `TimeScale.DiamondAlphaIntegrableOn`. -/
theorem DiamondAlphaIntegrableOn.mul_const {𝕋 : TimeScale} {a b : ℝ} {f : ℝ → ℝ}
    (hf : 𝕋.DiamondAlphaIntegrableOn a b f) (c : ℝ) :
    𝕋.DiamondAlphaIntegrableOn a b (fun s ↦ f s * c) :=
  ⟨hf.1.mul_const c, hf.2.mul_const c⟩

/-- Negation closure for `TimeScale.DiamondAlphaIntegrableOn`. -/
theorem DiamondAlphaIntegrableOn.neg {𝕋 : TimeScale} {a b : ℝ} {f : ℝ → ℝ}
    (hf : 𝕋.DiamondAlphaIntegrableOn a b f) :
    𝕋.DiamondAlphaIntegrableOn a b (fun s ↦ -f s) :=
  ⟨hf.1.neg, hf.2.neg⟩

/-- Product of a $\diamond_\alpha$-integrable function with a continuous function on `𝕋.Icc a b`
is $\diamond_\alpha$-integrable. -/
theorem DiamondAlphaIntegrableOn.mul_continuousOn {𝕋 : TimeScale} {a b : ℝ}
    {f g : ℝ → ℝ} (hf : 𝕋.DiamondAlphaIntegrableOn a b f) (hg : ContinuousOn g (𝕋.Icc a b)) :
    𝕋.DiamondAlphaIntegrableOn a b (fun s ↦ f s * g s) := by
  rw [diamondAlphaIntegrableOn_def, deltaIntegrableOn_def, nablaIntegrableOn_def,
    IntegrableOn, IntegrableOn]
  obtain ⟨C, hC⟩ := (𝕋.isCompact_Icc a b).exists_bound_of_continuousOn hg
  refine ⟨?_, ?_⟩
  · simpa only [mul_comm] using hf.1.bdd_mul
      ((hg.mono (Ico_subset_Icc_ts 𝕋 a b)).aestronglyMeasurable (𝕋.measurableSet_Ico a b))
      (ae_restrict_of_forall_mem (𝕋.measurableSet_Ico a b) fun x hx ↦
        hC x (Ico_subset_Icc_ts 𝕋 a b hx))
  · simpa only [mul_comm] using hf.2.bdd_mul
      ((hg.mono (Ioc_subset_Icc_ts 𝕋 a b)).aestronglyMeasurable (𝕋.measurableSet_Ioc a b))
      (ae_restrict_of_forall_mem (𝕋.measurableSet_Ioc a b) fun x hx ↦
        hC x (Ioc_subset_Icc_ts 𝕋 a b hx))

/-- Pointwise congruence on `𝕋.Icc a b` preserves `TimeScale.diamondAlphaIntegral`. -/
theorem diamondAlphaIntegral_congr {𝕋 : TimeScale} {α a b : ℝ} {f g : ℝ → ℝ}
    (hfg : ∀ s ∈ 𝕋.Icc a b, f s = g s) :
    𝕋.diamondAlphaIntegral α a b f = 𝕋.diamondAlphaIntegral α a b g := by
  rw [diamondAlphaIntegral_def, diamondAlphaIntegral_def, deltaIntegral_def, deltaIntegral_def,
    nablaIntegral_def, nablaIntegral_def,
    setIntegral_congr_fun (𝕋.measurableSet_Ico a b)
      (fun s hs ↦ hfg s (Ico_subset_Icc_ts 𝕋 a b hs)),
    setIntegral_congr_fun (𝕋.measurableSet_Ioc a b)
      (fun s hs ↦ hfg s (Ioc_subset_Icc_ts 𝕋 a b hs))]

/-- Additivity of `TimeScale.diamondAlphaIntegral`. -/
theorem diamondAlphaIntegral_add {𝕋 : TimeScale} {α a b : ℝ} {f g : ℝ → ℝ}
    (hf : 𝕋.DiamondAlphaIntegrableOn a b f) (hg : 𝕋.DiamondAlphaIntegrableOn a b g) :
    𝕋.diamondAlphaIntegral α a b (fun s ↦ f s + g s) =
      𝕋.diamondAlphaIntegral α a b f + 𝕋.diamondAlphaIntegral α a b g := by
  rw [diamondAlphaIntegral_def, diamondAlphaIntegral_def, diamondAlphaIntegral_def,
    deltaIntegral_def, deltaIntegral_def, deltaIntegral_def,
    nablaIntegral_def, nablaIntegral_def, nablaIntegral_def,
    integral_add hf.1 hg.1, integral_add hf.2 hg.2]
  ring

/-- Subtractivity of `TimeScale.diamondAlphaIntegral`. -/
theorem diamondAlphaIntegral_sub {𝕋 : TimeScale} {α a b : ℝ} {f g : ℝ → ℝ}
    (hf : 𝕋.DiamondAlphaIntegrableOn a b f) (hg : 𝕋.DiamondAlphaIntegrableOn a b g) :
    𝕋.diamondAlphaIntegral α a b (fun s ↦ f s - g s) =
      𝕋.diamondAlphaIntegral α a b f - 𝕋.diamondAlphaIntegral α a b g := by
  rw [diamondAlphaIntegral_def, diamondAlphaIntegral_def, diamondAlphaIntegral_def,
    deltaIntegral_def, deltaIntegral_def, deltaIntegral_def,
    nablaIntegral_def, nablaIntegral_def, nablaIntegral_def,
    integral_sub hf.1 hg.1, integral_sub hf.2 hg.2]
  ring

/-- Left scalar linearity of `TimeScale.diamondAlphaIntegral`. -/
theorem diamondAlphaIntegral_const_mul {𝕋 : TimeScale} (α a b c : ℝ) (f : ℝ → ℝ) :
    𝕋.diamondAlphaIntegral α a b (fun s ↦ c * f s) =
      c * 𝕋.diamondAlphaIntegral α a b f := by
  rw [diamondAlphaIntegral_def, diamondAlphaIntegral_def, deltaIntegral_def, deltaIntegral_def,
    nablaIntegral_def, nablaIntegral_def, integral_const_mul, integral_const_mul]
  ring

/-- Right scalar linearity of `TimeScale.diamondAlphaIntegral`. -/
theorem diamondAlphaIntegral_mul_const {𝕋 : TimeScale} (α a b c : ℝ) (f : ℝ → ℝ) :
    𝕋.diamondAlphaIntegral α a b (fun s ↦ f s * c) =
      𝕋.diamondAlphaIntegral α a b f * c := by
  rw [diamondAlphaIntegral_def, diamondAlphaIntegral_def, deltaIntegral_def, deltaIntegral_def,
    nablaIntegral_def, nablaIntegral_def, integral_mul_const, integral_mul_const]
  ring

/-- Nonnegativity of `TimeScale.diamondAlphaIntegral` for `α ∈ Set.Icc 0 1` and pointwise
nonnegative integrands on `𝕋.Icc a b`. -/
theorem diamondAlphaIntegral_nonneg {𝕋 : TimeScale} {α a b : ℝ} (hα : α ∈ Set.Icc 0 1)
    {f : ℝ → ℝ} (hf : ∀ s ∈ 𝕋.Icc a b, 0 ≤ f s) :
    0 ≤ 𝕋.diamondAlphaIntegral α a b f := by
  rw [diamondAlphaIntegral_def, deltaIntegral_def, nablaIntegral_def]
  have hd : 0 ≤ ∫ s in 𝕋.Ico a b, f s ∂𝕋.deltaMeasure :=
    setIntegral_nonneg (𝕋.measurableSet_Ico a b) fun s hs ↦ hf s (Ico_subset_Icc_ts 𝕋 a b hs)
  have hn : 0 ≤ ∫ s in 𝕋.Ioc a b, f s ∂𝕋.nablaMeasure :=
    setIntegral_nonneg (𝕋.measurableSet_Ioc a b) fun s hs ↦ hf s (Ioc_subset_Icc_ts 𝕋 a b hs)
  exact add_nonneg (mul_nonneg hα.1 hd) (mul_nonneg (sub_nonneg.mpr hα.2) hn)

/-- Monotonicity of `TimeScale.diamondAlphaIntegral` for `α ∈ Set.Icc 0 1`. -/
theorem diamondAlphaIntegral_mono {𝕋 : TimeScale} {α a b : ℝ} (hα : α ∈ Set.Icc 0 1)
    {f g : ℝ → ℝ} (hf : 𝕋.DiamondAlphaIntegrableOn a b f)
    (hg : 𝕋.DiamondAlphaIntegrableOn a b g) (hfg : ∀ s ∈ 𝕋.Icc a b, f s ≤ g s) :
    𝕋.diamondAlphaIntegral α a b f ≤ 𝕋.diamondAlphaIntegral α a b g := by
  have hnonneg : 0 ≤ 𝕋.diamondAlphaIntegral α a b (fun s ↦ g s - f s) :=
    diamondAlphaIntegral_nonneg hα fun s hs ↦ sub_nonneg.mpr (hfg s hs)
  rw [diamondAlphaIntegral_sub hg hf] at hnonneg
  linarith

/-- Constant evaluation of `TimeScale.deltaIntegral` for `a, b ∈ 𝕋` with `a ≤ b`. -/
theorem deltaIntegral_const {𝕋 : TimeScale} {a b : ℝ} (ha : a ∈ 𝕋) (hb : b ∈ 𝕋) (hab : a ≤ b)
    (c : ℝ) : 𝕋.deltaIntegral a b (fun _ ↦ c) = c * (b - a) := by
  rw [deltaIntegral_def, setIntegral_const, Measure.real_def, deltaMeasure_Ico_eq ha hb,
    ENNReal.toReal_ofReal (sub_nonneg.mpr hab), smul_eq_mul, mul_comm]

/-- Constant evaluation of `TimeScale.nablaIntegral` for `a, b ∈ 𝕋` with `a ≤ b`. -/
theorem nablaIntegral_const {𝕋 : TimeScale} {a b : ℝ} (ha : a ∈ 𝕋) (hb : b ∈ 𝕋) (hab : a ≤ b)
    (c : ℝ) : 𝕋.nablaIntegral a b (fun _ ↦ c) = c * (b - a) := by
  rw [nablaIntegral_def, setIntegral_const, Measure.real_def, nablaMeasure_Ioc_eq ha hb,
    ENNReal.toReal_ofReal (sub_nonneg.mpr hab), smul_eq_mul, mul_comm]

/-- Constant evaluation of `TimeScale.diamondAlphaIntegral` for `a, b ∈ 𝕋` with `a ≤ b`. -/
theorem diamondAlphaIntegral_const {𝕋 : TimeScale} {a b : ℝ} (ha : a ∈ 𝕋) (hb : b ∈ 𝕋)
    (hab : a ≤ b) (α c : ℝ) :
    𝕋.diamondAlphaIntegral α a b (fun _ ↦ c) = c * (b - a) := by
  rw [diamondAlphaIntegral_def, deltaIntegral_const ha hb hab c, nablaIntegral_const ha hb hab c]
  ring

end LinearityAndOrder

/-! ### 4. Canonical Time-Scale Integral Specializations -/

section Specializations

private lemma isEmpty_real_rightScatteredSet : IsEmpty TimeScale.real.rightScatteredSet := by
  refine ⟨fun ⟨t, ht⟩ ↦ ?_⟩
  have hlt := ht.2
  rw [real_sigma] at hlt
  exact lt_irrefl t hlt

private lemma isEmpty_real_leftScatteredSet : IsEmpty TimeScale.real.leftScatteredSet := by
  refine ⟨fun ⟨t, ht⟩ ↦ ?_⟩
  have hlt := ht.2
  rw [real_rho] at hlt
  exact lt_irrefl t hlt

private lemma real_coe_eq_univ : (TimeScale.real : Set ℝ) = Set.univ := by
  ext x; simp

/-- On `TimeScale.real`, `deltaMeasure` equals Lebesgue `volume`. -/
theorem deltaMeasure_real : TimeScale.real.deltaMeasure = volume := by
  have : IsEmpty TimeScale.real.rightScatteredSet := isEmpty_real_rightScatteredSet
  rw [deltaMeasure_def, real_coe_eq_univ, Measure.restrict_univ, Measure.sum_of_isEmpty, add_zero]

/-- On `TimeScale.real`, `nablaMeasure` equals Lebesgue `volume`. -/
theorem nablaMeasure_real : TimeScale.real.nablaMeasure = volume := by
  have : IsEmpty TimeScale.real.leftScatteredSet := isEmpty_real_leftScatteredSet
  rw [nablaMeasure_def, real_coe_eq_univ, Measure.restrict_univ, Measure.sum_of_isEmpty, add_zero]

/-- On `TimeScale.real`, `diamondAlphaIntegral` coincides with the Lebesgue interval integral
`∫ s in a..b, f s` whenever `a ≤ b`. -/
theorem diamondAlphaIntegral_real_eq {α a b : ℝ} (hab : a ≤ b) (f : ℝ → ℝ) :
    TimeScale.real.diamondAlphaIntegral α a b f = ∫ s in a..b, f s := by
  have hIco : TimeScale.real.Ico a b = Set.Ico a b := by
    rw [Ico_def, real_coe_eq_univ, Set.inter_univ]
  have hIoc : TimeScale.real.Ioc a b = Set.Ioc a b := by
    rw [Ioc_def, real_coe_eq_univ, Set.inter_univ]
  rw [diamondAlphaIntegral_def, deltaIntegral_def, nablaIntegral_def, deltaMeasure_real,
    nablaMeasure_real, hIco, hIoc, MeasureTheory.integral_Ico_eq_integral_Ioc,
    ← intervalIntegral.integral_of_le (μ := volume) hab]
  ring

private lemma measure_sum_equiv {ι κ : Type*} [Countable ι] [Countable κ]
    (e : ι ≃ κ) (μ : κ → Measure ℝ) :
    Measure.sum (fun i : ι ↦ μ (e i)) = Measure.sum μ := by
  ext A hA
  rw [Measure.sum_apply_of_countable, Measure.sum_apply_of_countable]
  exact e.tsum_eq fun k ↦ μ k A

private lemma setIntegral_sum_dirac_of_finset {ι : Type*} [Countable ι]
    (s : Set ℝ) (w : ι → ℝ) (x : ι → ℝ) (hw : ∀ i, 0 ≤ w i)
    (F : Finset ι) (hF : ∀ i, x i ∈ s ↔ i ∈ F) (f : ℝ → ℝ) :
    (∫ t in s, f t ∂Measure.sum (fun i : ι ↦ ENNReal.ofReal (w i) • Measure.dirac (x i))) =
      ∑ i ∈ F, w i * f (x i) := by
  classical
  let μi : ι → Measure ℝ := fun i ↦ (ENNReal.ofReal (w i) • Measure.dirac (x i)).restrict s
  have hrestrict :
      (Measure.sum (fun i : ι ↦ ENNReal.ofReal (w i) • Measure.dirac (x i))).restrict s =
        Measure.sum μi := by
    ext A hA
    rw [Measure.restrict_apply hA, Measure.sum_apply_of_countable, Measure.sum_apply_of_countable]
    refine tsum_congr fun i ↦ ?_
    rw [Measure.restrict_apply hA]
  have heval : ∀ i : ι, (∫ t, f t ∂μi i) = if i ∈ F then w i * f (x i) else 0 := by
    intro i
    dsimp only [μi]
    rw [Measure.restrict_smul, integral_smul_measure, ENNReal.toReal_ofReal (hw i),
      setIntegral_dirac f (x i) s]
    by_cases hi : i ∈ F
    · simp [hi, (hF i).mpr hi]
    · have hnot : x i ∉ s := fun hx ↦ hi ((hF i).mp hx)
      simp [hi, hnot]
  have hnorm : ∀ i : ι, (∫ t, ‖f t‖ ∂μi i) = if i ∈ F then w i * ‖f (x i)‖ else 0 := by
    intro i
    dsimp only [μi]
    rw [Measure.restrict_smul, integral_smul_measure, ENNReal.toReal_ofReal (hw i),
      setIntegral_dirac (fun t ↦ ‖f t‖) (x i) s]
    by_cases hi : i ∈ F
    · simp [hi, (hF i).mpr hi]
    · have hnot : x i ∉ s := fun hx ↦ hi ((hF i).mp hx)
      simp [hi, hnot]
  have hint : Integrable f (Measure.sum μi) := by
    refine integrable_sum_measure (fun i ↦ ?_) ?_
    · dsimp only [μi]
      rw [Measure.restrict_smul]
      exact ((integrable_dirac (f := f) (a := x i) (by simp)).restrict).smul_measure
        ENNReal.ofReal_ne_top
    · refine summable_of_ne_finset_zero (s := F) fun i hi ↦ ?_
      have h := hnorm i
      simp only [hi, ↓reduceIte] at h
      exact h
  rw [hrestrict, integral_sum_measure hint]
  simp_rw [heval]
  rw [tsum_eq_sum (s := F) fun i hi ↦ ite_eq_right_iff.mpr fun hmem ↦ absurd hmem hi]
  exact Finset.sum_congr rfl fun i hi ↦ ite_eq_left_iff.mpr fun hnot ↦ absurd hi hnot

/-- On `TimeScale.int`, the $\Delta$-integral over `[(m : ℝ), (n : ℝ)]_ℤ` equals the forward sum
`∑ k ∈ Finset.Ico m n, f (k : ℝ)`. -/
theorem deltaIntegral_int_eq (m n : ℤ) (f : ℝ → ℝ) :
    TimeScale.int.deltaIntegral (m : ℝ) (n : ℝ) f = ∑ k ∈ Finset.Ico m n, f (k : ℝ) := by
  have hvol : volume (TimeScale.int : Set ℝ) = 0 := by
    have hset : (TimeScale.int : Set ℝ) = Set.range (Int.cast : ℤ → ℝ) := by
      ext x; simp [mem_int_iff]
    rw [hset]
    exact (Set.countable_range _).measure_zero volume
  rw [deltaIntegral_def, deltaMeasure_def, Measure.restrict_eq_zero.mpr hvol, zero_add]
  let e : ℤ ≃ TimeScale.int.rightScatteredSet :=
    { toFun := fun k ↦ ⟨(k : ℝ), by rw [int_rightScatteredSet]; exact ⟨k, rfl⟩⟩
      invFun := fun t ↦ Classical.choose ((mem_int_iff).mp t.property.1)
      left_inv := fun k ↦ Int.cast_injective
        (Classical.choose_spec ((mem_int_iff).mp (⟨k, rfl⟩ : (k : ℝ) ∈ TimeScale.int)))
      right_inv := fun t ↦ Subtype.ext (Classical.choose_spec ((mem_int_iff).mp t.property.1)) }
  have hsum : Measure.sum (fun t : TimeScale.int.rightScatteredSet ↦
      ENNReal.ofReal (TimeScale.int.mu t.val) • Measure.dirac t.val) =
      Measure.sum (fun k : ℤ ↦ ENNReal.ofReal 1 • Measure.dirac (k : ℝ)) := by
    rw [← measure_sum_equiv e]
    congr 1
    ext k
    simp [e, int_mu]
  rw [hsum]
  have hres := setIntegral_sum_dirac_of_finset (TimeScale.int.Ico (m : ℝ) (n : ℝ))
    (fun _ ↦ 1) (fun k : ℤ ↦ (k : ℝ))
    (fun _ ↦ zero_le_one) (Finset.Ico m n)
    (fun k ↦ by
      simp only [mem_Ico, mem_int_iff, exists_apply_eq_apply, and_true, Finset.mem_Ico,
        Int.cast_le, Int.cast_lt]) f
  simpa only [one_mul] using hres

/-- On `TimeScale.int`, the $\nabla$-integral over `[(m : ℝ), (n : ℝ)]_ℤ` equals the backward sum
`∑ k ∈ Finset.Ioc m n, f (k : ℝ)`. -/
theorem nablaIntegral_int_eq (m n : ℤ) (f : ℝ → ℝ) :
    TimeScale.int.nablaIntegral (m : ℝ) (n : ℝ) f = ∑ k ∈ Finset.Ioc m n, f (k : ℝ) := by
  have hvol : volume (TimeScale.int : Set ℝ) = 0 := by
    have hset : (TimeScale.int : Set ℝ) = Set.range (Int.cast : ℤ → ℝ) := by
      ext x; simp [mem_int_iff]
    rw [hset]
    exact (Set.countable_range _).measure_zero volume
  rw [nablaIntegral_def, nablaMeasure_def, Measure.restrict_eq_zero.mpr hvol, zero_add]
  let e : ℤ ≃ TimeScale.int.leftScatteredSet :=
    { toFun := fun k ↦ ⟨(k : ℝ), by rw [int_leftScatteredSet]; exact ⟨k, rfl⟩⟩
      invFun := fun t ↦ Classical.choose ((mem_int_iff).mp t.property.1)
      left_inv := fun k ↦ Int.cast_injective
        (Classical.choose_spec ((mem_int_iff).mp (⟨k, rfl⟩ : (k : ℝ) ∈ TimeScale.int)))
      right_inv := fun t ↦ Subtype.ext (Classical.choose_spec ((mem_int_iff).mp t.property.1)) }
  have hsum : Measure.sum (fun t : TimeScale.int.leftScatteredSet ↦
      ENNReal.ofReal (TimeScale.int.nu t.val) • Measure.dirac t.val) =
      Measure.sum (fun k : ℤ ↦ ENNReal.ofReal 1 • Measure.dirac (k : ℝ)) := by
    rw [← measure_sum_equiv e]
    congr 1
    ext k
    simp [e, int_nu]
  rw [hsum]
  have hres := setIntegral_sum_dirac_of_finset (TimeScale.int.Ioc (m : ℝ) (n : ℝ))
    (fun _ ↦ 1) (fun k : ℤ ↦ (k : ℝ))
    (fun _ ↦ zero_le_one) (Finset.Ioc m n)
    (fun k ↦ by
      simp only [mem_Ioc, mem_int_iff, exists_apply_eq_apply, and_true, Finset.mem_Ioc,
        Int.cast_lt, Int.cast_le]) f
  simpa only [one_mul] using hres

/-- On `TimeScale.int`, the diamond-$\alpha$ integral over `[(m : ℝ), (n : ℝ)]_ℤ` equals
`α * (∑ k ∈ Finset.Ico m n, f (k : ℝ)) + (1 - α) * (∑ k ∈ Finset.Ioc m n, f (k : ℝ))`. -/
theorem diamondAlphaIntegral_int_eq (α : ℝ) (m n : ℤ) (f : ℝ → ℝ) :
    TimeScale.int.diamondAlphaIntegral α (m : ℝ) (n : ℝ) f =
      α * (∑ k ∈ Finset.Ico m n, f (k : ℝ)) + (1 - α) * (∑ k ∈ Finset.Ioc m n, f (k : ℝ)) := by
  rw [diamondAlphaIntegral_def, deltaIntegral_int_eq, nablaIntegral_int_eq]

/-- On `TimeScale.quantum q hq` (`1 < q`), the $\Delta$-integral over `[q ^ m, q ^ n]` equals the
Jackson forward $q$-sum `∑ k ∈ Finset.Ico m n, (q - 1) * q ^ k * f (q ^ k)`. -/
theorem deltaIntegral_quantum_eq {q : ℝ} (hq : 1 < q) (m n : ℕ) (f : ℝ → ℝ) :
    (TimeScale.quantum q hq).deltaIntegral (q ^ m) (q ^ n) f =
      ∑ k ∈ Finset.Ico m n, (q - 1) * q ^ k * f (q ^ k) := by
  have hvol : volume ((TimeScale.quantum q hq : Set ℝ)) = 0 :=
    (Set.countable_range _).measure_zero volume
  rw [deltaIntegral_def, deltaMeasure_def, Measure.restrict_eq_zero.mpr hvol, zero_add]
  have hinj : Function.Injective (fun k : ℕ ↦ q ^ k) :=
    (pow_right_strictMono₀ hq).injective
  let e : ℕ ≃ (TimeScale.quantum q hq).rightScatteredSet :=
    { toFun := fun k ↦ ⟨q ^ k, by rw [quantum_rightScatteredSet]; exact pow_mem_quantum hq k⟩
      invFun := fun t ↦ Classical.choose ((mem_quantum_iff hq).mp t.property.1)
      left_inv := fun k ↦ hinj (Classical.choose_spec
        ((mem_quantum_iff hq).mp (pow_mem_quantum hq k)))
      right_inv := fun t ↦ Subtype.ext (Classical.choose_spec
          ((mem_quantum_iff hq).mp t.property.1)) }
  have hsum : Measure.sum (fun t : (TimeScale.quantum q hq).rightScatteredSet ↦
      ENNReal.ofReal ((TimeScale.quantum q hq).mu t.val) • Measure.dirac t.val) =
      Measure.sum (fun k : ℕ ↦ ENNReal.ofReal ((q - 1) * q ^ k) • Measure.dirac (q ^ k)) := by
    rw [← measure_sum_equiv e]
    congr 1
    ext k
    simp [e, quantum_mu]
  rw [hsum]
  exact setIntegral_sum_dirac_of_finset ((TimeScale.quantum q hq).Ico (q ^ m) (q ^ n))
    (fun k : ℕ ↦ (q - 1) * q ^ k) (fun k : ℕ ↦ q ^ k)
    (fun k ↦ mul_nonneg (sub_nonneg.mpr hq.le) (pow_nonneg (zero_le_one.trans hq.le) k))
    (Finset.Ico m n)
    (fun k ↦ by
      simp only [mem_Ico, pow_mem_quantum, and_true, Finset.mem_Ico,
        pow_le_pow_iff_right₀ hq, pow_lt_pow_iff_right₀ hq]) f

/-- On `TimeScale.quantum q hq` (`1 < q`), the $\nabla$-integral over `[q ^ m, q ^ n]` equals the
backward $q$-sum `∑ k ∈ Finset.Ico m n, (q - 1) * q ^ k * f (q ^ (k + 1))`. -/
theorem nablaIntegral_quantum_eq {q : ℝ} (hq : 1 < q) (m n : ℕ) (f : ℝ → ℝ) :
    (TimeScale.quantum q hq).nablaIntegral (q ^ m) (q ^ n) f =
      ∑ k ∈ Finset.Ico m n, (q - 1) * q ^ k * f (q ^ (k + 1)) := by
  have hvol : volume ((TimeScale.quantum q hq : Set ℝ)) = 0 :=
    (Set.countable_range _).measure_zero volume
  rw [nablaIntegral_def, nablaMeasure_def, Measure.restrict_eq_zero.mpr hvol, zero_add]
  have hinj : Function.Injective (fun k : ℕ ↦ q ^ (k + 1)) :=
    fun a b h ↦ Nat.succ.inj ((pow_right_strictMono₀ hq).injective h)
  let e : ℕ ≃ (TimeScale.quantum q hq).leftScatteredSet :=
    { toFun := fun k ↦ ⟨q ^ (k + 1), by
        rw [quantum_leftScatteredSet]
        exact ⟨pow_mem_quantum hq (k + 1), (pow_lt_pow_right₀ hq (Nat.succ_pos k)).ne'⟩⟩
      invFun := fun t ↦ Classical.choose ((mem_quantum_iff hq).mp t.property.1) - 1
      left_inv := fun k ↦ by
        dsimp only
        have hm := Classical.choose_spec ((mem_quantum_iff hq).mp (pow_mem_quantum hq (k + 1)))
        have hsucc : Classical.choose ((mem_quantum_iff hq).mp
            (pow_mem_quantum hq (k + 1))) = k + 1 :=
          (pow_right_strictMono₀ hq).injective hm
        omega
      right_inv := fun t ↦ by
        ext
        dsimp only
        have hm := Classical.choose_spec ((mem_quantum_iff hq).mp t.property.1)
        have hne0 : Classical.choose ((mem_quantum_iff hq).mp t.property.1) ≠ 0 := by
          intro h0
          have ht1 : t.val = 1 := by rw [← hm, h0, pow_zero]
          have hrho := t.property.2
          rw [ht1, quantum_rho_one hq] at hrho
          exact lt_irrefl 1 hrho
        have hsucc : Classical.choose ((mem_quantum_iff hq).mp t.property.1) - 1 + 1 =
            Classical.choose ((mem_quantum_iff hq).mp t.property.1) :=
          Nat.sub_add_cancel (Nat.pos_of_ne_zero hne0)
        rw [hsucc, hm] }
  have hsum : Measure.sum (fun t : (TimeScale.quantum q hq).leftScatteredSet ↦
      ENNReal.ofReal ((TimeScale.quantum q hq).nu t.val) • Measure.dirac t.val) =
      Measure.sum (fun k : ℕ ↦ ENNReal.ofReal ((q - 1) * q ^ k) • Measure.dirac (q ^ (k + 1))) := by
    rw [← measure_sum_equiv e]
    congr 1
    ext k
    simp [e, quantum_nu_succ]
  rw [hsum]
  exact setIntegral_sum_dirac_of_finset ((TimeScale.quantum q hq).Ioc (q ^ m) (q ^ n))
    (fun k : ℕ ↦ (q - 1) * q ^ k) (fun k : ℕ ↦ q ^ (k + 1))
    (fun k ↦ mul_nonneg (sub_nonneg.mpr hq.le) (pow_nonneg (zero_le_one.trans hq.le) k))
    (Finset.Ico m n)
    (fun k ↦ by
      simp only [mem_Ioc, pow_mem_quantum, and_true, Finset.mem_Ico,
        pow_lt_pow_iff_right₀ hq, pow_le_pow_iff_right₀ hq, Nat.lt_succ_iff, Nat.succ_le_iff]) f

/-- On `TimeScale.quantum q hq` (`1 < q`), the diamond-$\alpha$ integral over `[q ^ m, q ^ n]`
equals `α * (∑ k ∈ Finset.Ico m n, (q - 1) * q ^ k * f (q ^ k)) +
(1 - α) * (∑ k ∈ Finset.Ico m n, (q - 1) * q ^ k * f (q ^ (k + 1)))`. -/
theorem diamondAlphaIntegral_quantum_eq {q : ℝ} (hq : 1 < q) (α : ℝ) (m n : ℕ) (f : ℝ → ℝ) :
    (TimeScale.quantum q hq).diamondAlphaIntegral α (q ^ m) (q ^ n) f =
      α * (∑ k ∈ Finset.Ico m n, (q - 1) * q ^ k * f (q ^ k)) +
        (1 - α) * (∑ k ∈ Finset.Ico m n, (q - 1) * q ^ k * f (q ^ (k + 1))) := by
  rw [diamondAlphaIntegral_def, deltaIntegral_quantum_eq hq, nablaIntegral_quantum_eq hq]

end Specializations

end TimeScale
