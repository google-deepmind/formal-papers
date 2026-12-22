module

public import PaperLib.Probability.Copula.Measure
public import TauCeti.MeasureTheory.OptimalTransport.Compactness

import Mathlib.MeasureTheory.Constructions.BorelSpace.Order
import TauCeti.MeasureTheory.Measure.Real

/-!
# Permutons, Bivariate Copulas, and Weak Compactness

This module develops **permutons** as Borel probability measures on `ℝ × ℝ` whose coordinate
marginals both equal `ProbabilityTheory.unitUniformMeasure` (`TauCeti.IsCoupling μ
unitUniformMeasure unitUniformMeasure`), together with their strip/marginal characterization on
`[0, 1] × [0, 1]`, the canonical Sklar equivalence `Permuton.ofCopula : Copula ≃ Permuton`,
canonical permutons (`id`, `antiId`, `indep`), involutive symmetries (`swap`, `reflectFst`,
`reflectSnd`) and convex mixtures (`mix`), and weak closedness and compactness of `Permuton`
inherited from `MeasureTheory.ProbabilityMeasure (ℝ × ℝ)`.

## Main declarations

* `ProbabilityTheory.IsPermuton`, `ProbabilityTheory.isPermuton_iff_strip`: permuton predicate,
  support and marginal properties, and characterization by `[a, b] × [0, 1]` and `[0, 1] × [a, b]`
  strip measures.
* `ProbabilityTheory.Permuton`, `ProbabilityTheory.Permuton.toProbMeasure`,
  `ProbabilityTheory.Permuton.instTopologicalSpace`, `ProbabilityTheory.Permuton.instCompactSpace`:
  bundled permuton type, weak topology, Hausdorffness, and Prokhorov weak compactness.
* `ProbabilityTheory.Permuton.ofCopula`: explicit bijection `Copula ≃ Permuton` via
  `Copula.measure` and `sklarCopula`.
* `ProbabilityTheory.Permuton.id`, `ProbabilityTheory.Permuton.antiId`,
  `ProbabilityTheory.Permuton.indep`, `ProbabilityTheory.Permuton.swap`,
  `ProbabilityTheory.Permuton.reflectFst`, `ProbabilityTheory.Permuton.reflectSnd`,
  `ProbabilityTheory.Permuton.mix`: canonical permutons, geometric symmetries, and convex mixtures.
* `ProbabilityTheory.Permuton.instNontrivial`, `ProbabilityTheory.exists_isPermuton`,
  `ProbabilityTheory.exists_not_isPermuton`: non-vacuity and negative witnesses.
-/

public section

noncomputable section

open Filter Function MeasureTheory Set Topology
open scoped BoundedContinuousFunction ENNReal

namespace ProbabilityTheory

/-! ### 1. The `IsPermuton` Predicate and Strip Characterization -/

/-- A Borel measure `μ` on `ℝ × ℝ` is a **permuton** when it is a self-coupling of the unit
uniform law `unitUniformMeasure`, i.e., `μ.fst = unitUniformMeasure` and
`μ.snd = unitUniformMeasure`. -/
def IsPermuton (μ : Measure (ℝ × ℝ)) : Prop :=
  TauCeti.IsCoupling μ unitUniformMeasure unitUniformMeasure

/-- Definitional unfolding of `ProbabilityTheory.IsPermuton` via `TauCeti.IsCoupling`. -/
theorem isPermuton_def {μ : Measure (ℝ × ℝ)} :
    IsPermuton μ ↔ TauCeti.IsCoupling μ unitUniformMeasure unitUniformMeasure := Iff.rfl

/-- Characterization of `ProbabilityTheory.IsPermuton` by its two marginal identities. -/
@[simp, grind =]
theorem isPermuton_iff {μ : Measure (ℝ × ℝ)} :
    IsPermuton μ ↔ μ.fst = unitUniformMeasure ∧ μ.snd = unitUniformMeasure :=
  ⟨fun h ↦ ⟨h.fst_eq, h.snd_eq⟩, fun ⟨h₁, h₂⟩ ↦ ⟨h₁, h₂⟩⟩

namespace IsPermuton

/-- Unpack `IsPermuton μ` as a `TauCeti.IsCoupling`. -/
theorem isCoupling {μ : Measure (ℝ × ℝ)} (hμ : IsPermuton μ) :
    TauCeti.IsCoupling μ unitUniformMeasure unitUniformMeasure := hμ

/-- Every permuton is a probability measure on `ℝ × ℝ`. -/
theorem isProbabilityMeasure {μ : Measure (ℝ × ℝ)} (hμ : IsPermuton μ) :
    IsProbabilityMeasure μ := hμ.isCoupling.isProbabilityMeasure

/-- The first marginal of a permuton is `unitUniformMeasure`. -/
theorem fst_eq {μ : Measure (ℝ × ℝ)} (hμ : IsPermuton μ) : μ.fst = unitUniformMeasure :=
  hμ.isCoupling.fst_eq

/-- The second marginal of a permuton is `unitUniformMeasure`. -/
theorem snd_eq {μ : Measure (ℝ × ℝ)} (hμ : IsPermuton μ) : μ.snd = unitUniformMeasure :=
  hμ.isCoupling.snd_eq

/-- The first marginal of a permuton is atomless. -/
theorem nullSingletonClass_fst {μ : Measure (ℝ × ℝ)} (hμ : IsPermuton μ) :
    NullSingletonClass μ.fst := by
  rw [hμ.fst_eq]; infer_instance

/-- The second marginal of a permuton is atomless. -/
theorem nullSingletonClass_snd {μ : Measure (ℝ × ℝ)} (hμ : IsPermuton μ) :
    NullSingletonClass μ.snd := by
  rw [hμ.snd_eq]; infer_instance

/-- Almost every point under a permuton lies in `[0, 1] × [0, 1]`. -/
theorem ae_mem_Icc {μ : Measure (ℝ × ℝ)} (hμ : IsPermuton μ) :
    ∀ᵐ p ∂μ, p.1 ∈ Set.Icc (0 : ℝ) 1 ∧ p.2 ∈ Set.Icc (0 : ℝ) 1 := by
  have h1 : ∀ᵐ p ∂μ, p.1 ∈ Set.Icc (0 : ℝ) 1 :=
    hμ.isCoupling.measurePreserving_fst.quasiMeasurePreserving.ae ae_mem_Icc_unitUniformMeasure
  have h2 : ∀ᵐ p ∂μ, p.2 ∈ Set.Icc (0 : ℝ) 1 :=
    hμ.isCoupling.measurePreserving_snd.quasiMeasurePreserving.ae ae_mem_Icc_unitUniformMeasure
  exact h1.and h2

/-- Almost every point under a permuton lies in `(0, 1) × (0, 1)`. -/
theorem ae_mem_Ioo {μ : Measure (ℝ × ℝ)} (hμ : IsPermuton μ) :
    ∀ᵐ p ∂μ, p.1 ∈ Set.Ioo (0 : ℝ) 1 ∧ p.2 ∈ Set.Ioo (0 : ℝ) 1 := by
  have h1 : ∀ᵐ p ∂μ, p.1 ∈ Set.Ioo (0 : ℝ) 1 :=
    hμ.isCoupling.measurePreserving_fst.quasiMeasurePreserving.ae ae_mem_Ioo_unitUniformMeasure
  have h2 : ∀ᵐ p ∂μ, p.2 ∈ Set.Ioo (0 : ℝ) 1 :=
    hμ.isCoupling.measurePreserving_snd.quasiMeasurePreserving.ae ae_mem_Ioo_unitUniformMeasure
  exact h1.and h2

/-- A permuton gives the complement of `[0, 1] × [0, 1]` measure zero. -/
theorem measure_compl_Icc_prod_Icc {μ : Measure (ℝ × ℝ)} (hμ : IsPermuton μ) :
    μ (Set.Icc (0 : ℝ) 1 ×ˢ Set.Icc (0 : ℝ) 1)ᶜ = 0 :=
  ae_iff.mp (hμ.ae_mem_Icc.mono fun _ hp ↦ hp)

/-- First marginal CDF evaluation of a permuton. -/
theorem measureReal_Iic_prod_univ {μ : Measure (ℝ × ℝ)} (hμ : IsPermuton μ) (x : ℝ) :
    μ.real (Set.Iic x ×ˢ Set.univ) = max 0 (min x 1) := by
  rw [measureReal_def, hμ.isCoupling.measure_prod_univ measurableSet_Iic, ← measureReal_def,
    measureReal_Iic_unitUniformMeasure]

/-- Second marginal CDF evaluation of a permuton. -/
theorem measureReal_univ_prod_Iic {μ : Measure (ℝ × ℝ)} (hμ : IsPermuton μ) (y : ℝ) :
    μ.real (Set.univ ×ˢ Set.Iic y) = max 0 (min y 1) := by
  rw [measureReal_def, hμ.isCoupling.measure_univ_prod measurableSet_Iic, ← measureReal_def,
    measureReal_Iic_unitUniformMeasure]

/-- Vertical strip mass: for `0 ≤ a ≤ b ≤ 1`, `μ.real ([a, b] × [0, 1]) = b - a`. -/
theorem measureReal_Icc_prod_Icc_fst {μ : Measure (ℝ × ℝ)} (hμ : IsPermuton μ)
    {a b : ℝ} (ha : 0 ≤ a) (hab : a ≤ b) (hb : b ≤ 1) :
    μ.real (Set.Icc a b ×ˢ Set.Icc (0 : ℝ) 1) = b - a := by
  have hae : (Set.Icc a b ×ˢ Set.Icc (0 : ℝ) 1 : Set (ℝ × ℝ)) =ᵐ[μ] Set.Icc a b ×ˢ Set.univ := by
    filter_upwards [hμ.ae_mem_Icc] with p hp
    exact ⟨fun ⟨h1, _⟩ ↦ ⟨h1, trivial⟩, fun ⟨h1, _⟩ ↦ ⟨h1, hp.2⟩⟩
  rw [measureReal_congr hae, measureReal_def, hμ.isCoupling.measure_prod_univ measurableSet_Icc,
    unitUniformMeasure_def, Measure.restrict_apply measurableSet_Icc]
  have hinter : Set.Icc a b ∩ Set.Icc (0 : ℝ) 1 = Set.Icc a b :=
    Set.inter_eq_left.mpr (Set.Icc_subset_Icc ha hb)
  rw [hinter, Real.volume_Icc, ENNReal.toReal_ofReal (sub_nonneg.mpr hab)]

/-- Horizontal strip mass: for `0 ≤ a ≤ b ≤ 1`, `μ.real ([0, 1] × [a, b]) = b - a`. -/
theorem measureReal_Icc_prod_Icc_snd {μ : Measure (ℝ × ℝ)} (hμ : IsPermuton μ)
    {a b : ℝ} (ha : 0 ≤ a) (hab : a ≤ b) (hb : b ≤ 1) :
    μ.real (Set.Icc (0 : ℝ) 1 ×ˢ Set.Icc a b) = b - a := by
  have hae : (Set.Icc (0 : ℝ) 1 ×ˢ Set.Icc a b : Set (ℝ × ℝ)) =ᵐ[μ] Set.univ ×ˢ Set.Icc a b := by
    filter_upwards [hμ.ae_mem_Icc] with p hp
    exact ⟨fun ⟨_, h2⟩ ↦ ⟨trivial, h2⟩, fun ⟨_, h2⟩ ↦ ⟨hp.1, h2⟩⟩
  rw [measureReal_congr hae, measureReal_def, hμ.isCoupling.measure_univ_prod measurableSet_Icc,
    unitUniformMeasure_def, Measure.restrict_apply measurableSet_Icc]
  have hinter : Set.Icc a b ∩ Set.Icc (0 : ℝ) 1 = Set.Icc a b :=
    Set.inter_eq_left.mpr (Set.Icc_subset_Icc ha hb)
  rw [hinter, Real.volume_Icc, ENNReal.toReal_ofReal (sub_nonneg.mpr hab)]

end IsPermuton

/-- **Strip characterization of permutons**: a Borel probability measure `μ` supported on
`[0, 1] × [0, 1]` is a permuton if and only if every vertical strip `[a, b] × [0, 1]` and every
horizontal strip `[0, 1] × [a, b]` (`0 ≤ a ≤ b ≤ 1`) has mass `b - a`. -/
theorem isPermuton_iff_strip {μ : Measure (ℝ × ℝ)} [IsProbabilityMeasure μ]
    (hsupp : μ (Set.Icc (0 : ℝ) 1 ×ˢ Set.Icc (0 : ℝ) 1)ᶜ = 0) :
    IsPermuton μ ↔
      (∀ ⦃a b : ℝ⦄, 0 ≤ a → a ≤ b → b ≤ 1 →
        μ.real (Set.Icc a b ×ˢ Set.Icc (0 : ℝ) 1) = b - a) ∧
      (∀ ⦃a b : ℝ⦄, 0 ≤ a → a ≤ b → b ≤ 1 →
        μ.real (Set.Icc (0 : ℝ) 1 ×ˢ Set.Icc a b) = b - a) := by
  refine ⟨fun hμ ↦ ⟨fun _ _ ha hab hb ↦ hμ.measureReal_Icc_prod_Icc_fst ha hab hb,
      fun _ _ ha hab hb ↦ hμ.measureReal_Icc_prod_Icc_snd ha hab hb⟩, fun ⟨hfst, hsnd⟩ ↦ ?_⟩
  have hae : ∀ᵐ p ∂μ, p.1 ∈ Set.Icc (0 : ℝ) 1 ∧ p.2 ∈ Set.Icc (0 : ℝ) 1 := by
    rw [ae_iff]; exact hsupp
  rw [isPermuton_iff]
  refine ⟨Measure.ext_of_Iic μ.fst unitUniformMeasure fun x ↦ ?_,
      Measure.ext_of_Iic μ.snd unitUniformMeasure fun y ↦ ?_⟩
  · rw [← ofReal_measureReal, ← ofReal_measureReal]; congr 1
    rw [Measure.fst, map_measureReal_apply measurable_fst measurableSet_Iic,
      measureReal_Iic_unitUniformMeasure]
    rcases lt_or_ge x 0 with hx0 | hx0
    · rw [min_eq_left (hx0.le.trans zero_le_one), max_eq_left hx0.le]
      have hemp : (Prod.fst ⁻¹' Set.Iic x : Set (ℝ × ℝ)) =ᵐ[μ] ∅ := by
        filter_upwards [hae] with p hp
        exact ⟨fun h ↦ hx0.not_ge (hp.1.1.trans h), False.elim⟩
      rw [measureReal_congr hemp, measureReal_empty]
    · rcases le_or_gt x 1 with hx1 | hx1
      · rw [min_eq_left hx1, max_eq_right hx0]
        have heq : (Prod.fst ⁻¹' Set.Iic x : Set (ℝ × ℝ)) =ᵐ[μ]
            Set.Icc 0 x ×ˢ Set.Icc (0 : ℝ) 1 := by
          filter_upwards [hae] with p hp
          exact ⟨fun h ↦ ⟨⟨hp.1.1, h⟩, hp.2⟩, fun ⟨⟨_, h⟩, _⟩ ↦ h⟩
        rw [measureReal_congr heq, hfst le_rfl hx0 hx1, sub_zero]
      · rw [min_eq_right hx1.le, max_eq_right zero_le_one]
        have huniv : (Prod.fst ⁻¹' Set.Iic x : Set (ℝ × ℝ)) =ᵐ[μ] Set.univ := by
          filter_upwards [hae] with p hp
          exact ⟨fun _ ↦ trivial, fun _ ↦ hp.1.2.trans hx1.le⟩
        rw [measureReal_congr huniv, probReal_univ]
  · rw [← ofReal_measureReal, ← ofReal_measureReal]; congr 1
    rw [Measure.snd, map_measureReal_apply measurable_snd measurableSet_Iic,
      measureReal_Iic_unitUniformMeasure]
    rcases lt_or_ge y 0 with hy0 | hy0
    · rw [min_eq_left (hy0.le.trans zero_le_one), max_eq_left hy0.le]
      have hemp : (Prod.snd ⁻¹' Set.Iic y : Set (ℝ × ℝ)) =ᵐ[μ] ∅ := by
        filter_upwards [hae] with p hp
        exact ⟨fun h ↦ hy0.not_ge (hp.2.1.trans h), False.elim⟩
      rw [measureReal_congr hemp, measureReal_empty]
    · rcases le_or_gt y 1 with hy1 | hy1
      · rw [min_eq_left hy1, max_eq_right hy0]
        have heq : (Prod.snd ⁻¹' Set.Iic y : Set (ℝ × ℝ)) =ᵐ[μ]
            Set.Icc (0 : ℝ) 1 ×ˢ Set.Icc 0 y := by
          filter_upwards [hae] with p hp
          exact ⟨fun h ↦ ⟨hp.1, ⟨hp.2.1, h⟩⟩, fun ⟨_, ⟨_, h⟩⟩ ↦ h⟩
        rw [measureReal_congr heq, hsnd le_rfl hy0 hy1, sub_zero]
      · rw [min_eq_right hy1.le, max_eq_right zero_le_one]
        have huniv : (Prod.snd ⁻¹' Set.Iic y : Set (ℝ × ℝ)) =ᵐ[μ] Set.univ := by
          filter_upwards [hae] with p hp
          exact ⟨fun _ ↦ trivial, fun _ ↦ hp.2.2.trans hy1.le⟩
        rw [measureReal_congr huniv, probReal_univ]

/-! ### 2. Bundled `Permuton` Type, Weak Topology, and Compactness -/

/-- A bundled **permuton**: a Borel measure on `ℝ × ℝ` whose coordinate marginals are both
`unitUniformMeasure`. -/
@[ext]
structure Permuton where
  /-- The underlying Borel probability measure on `ℝ × ℝ`. -/
  toMeasure : Measure (ℝ × ℝ)
  /-- Both coordinate marginals equal `unitUniformMeasure`. -/
  isPermuton' : IsPermuton toMeasure

namespace Permuton

/-- Every bundled permuton satisfies `IsPermuton`. -/
theorem isPermuton (μ : Permuton) : IsPermuton μ.toMeasure := μ.isPermuton'

/-- Every bundled permuton carries an `IsProbabilityMeasure` instance on `μ.toMeasure`. -/
instance instIsProbabilityMeasure (μ : Permuton) : IsProbabilityMeasure μ.toMeasure :=
  μ.isPermuton.isProbabilityMeasure

/-- The first marginal of a bundled permuton is `unitUniformMeasure`. -/
@[simp] theorem fst_toMeasure (μ : Permuton) : μ.toMeasure.fst = unitUniformMeasure :=
  μ.isPermuton.fst_eq

/-- The second marginal of a bundled permuton is `unitUniformMeasure`. -/
@[simp] theorem snd_toMeasure (μ : Permuton) : μ.toMeasure.snd = unitUniformMeasure :=
  μ.isPermuton.snd_eq

/-- The first marginal of a bundled permuton is atomless. -/
instance instNullSingletonClassFst (μ : Permuton) : NullSingletonClass μ.toMeasure.fst :=
  μ.isPermuton.nullSingletonClass_fst

/-- The second marginal of a bundled permuton is atomless. -/
instance instNullSingletonClassSnd (μ : Permuton) : NullSingletonClass μ.toMeasure.snd :=
  μ.isPermuton.nullSingletonClass_snd

/-- Almost every point under `μ.toMeasure` lies in `[0, 1] × [0, 1]`. -/
theorem ae_mem_Icc (μ : Permuton) :
    ∀ᵐ p ∂μ.toMeasure, p.1 ∈ Set.Icc (0 : ℝ) 1 ∧ p.2 ∈ Set.Icc (0 : ℝ) 1 :=
  μ.isPermuton.ae_mem_Icc

/-- Almost every point under `μ.toMeasure` lies in `(0, 1) × (0, 1)`. -/
theorem ae_mem_Ioo (μ : Permuton) :
    ∀ᵐ p ∂μ.toMeasure, p.1 ∈ Set.Ioo (0 : ℝ) 1 ∧ p.2 ∈ Set.Ioo (0 : ℝ) 1 :=
  μ.isPermuton.ae_mem_Ioo

/-- The unit uniform measure bundled as a `ProbabilityMeasure ℝ`. -/
def unitUniformProbMeasure : ProbabilityMeasure ℝ :=
  unitUniformMeasure.toProbabilityMeasure

@[simp]
theorem toMeasure_unitUniformProbMeasure :
    unitUniformProbMeasure.toMeasure = unitUniformMeasure := by rfl

/-- View a permuton as a `MeasureTheory.ProbabilityMeasure (ℝ × ℝ)`. -/
def toProbMeasure (μ : Permuton) : ProbabilityMeasure (ℝ × ℝ) :=
  μ.toMeasure.toProbabilityMeasure

/-- Definitional unfolding of `Permuton.toProbMeasure`. -/
theorem toProbMeasure_def (μ : Permuton) :
    μ.toProbMeasure = μ.toMeasure.toProbabilityMeasure := by rfl

@[simp]
theorem toMeasure_toProbMeasure (μ : Permuton) : μ.toProbMeasure.toMeasure = μ.toMeasure := by
  rfl

/-- `Permuton.toProbMeasure` is injective. -/
theorem toProbMeasure_injective : Function.Injective toProbMeasure := fun _ _ h ↦
  Permuton.ext (congrArg ProbabilityMeasure.toMeasure h)

/-- Canonical equivalence between `Permuton` and `TauCeti.Coupling unitUniformProbMeasure
unitUniformProbMeasure`. -/
def toCouplingEquiv :
    Permuton ≃ TauCeti.Coupling unitUniformProbMeasure unitUniformProbMeasure where
  toFun μ := ⟨μ.toProbMeasure, μ.isPermuton⟩
  invFun π := ⟨π.val.toMeasure, π.property⟩
  left_inv _ := rfl
  right_inv _ := rfl

@[simp]
theorem coe_toCouplingEquiv_apply (μ : Permuton) :
    (toCouplingEquiv μ : ProbabilityMeasure (ℝ × ℝ)) = μ.toProbMeasure := by rfl

@[simp]
theorem toMeasure_toCouplingEquiv_symm
    (π : TauCeti.Coupling unitUniformProbMeasure unitUniformProbMeasure) :
    (toCouplingEquiv.symm π).toMeasure = π.val.toMeasure := by rfl

/-- The **weak topology** on `Permuton`, induced from `MeasureTheory.ProbabilityMeasure (ℝ × ℝ)`
along `Permuton.toProbMeasure`. -/
instance instTopologicalSpace : TopologicalSpace Permuton :=
  TopologicalSpace.induced toProbMeasure inferInstance

/-- `Permuton.toProbMeasure` is a topological embedding onto a closed subset of
`MeasureTheory.ProbabilityMeasure (ℝ × ℝ)`. -/
theorem isClosedEmbedding_toProbMeasure : Topology.IsClosedEmbedding toProbMeasure := by
  have hrange : Set.range toProbMeasure =
      {π : ProbabilityMeasure (ℝ × ℝ) |
        TauCeti.IsCoupling π.toMeasure unitUniformProbMeasure.toMeasure
          unitUniformProbMeasure.toMeasure} := by
    ext π
    exact ⟨fun ⟨μ, hμ⟩ ↦ hμ ▸ μ.isPermuton, fun hπ ↦ ⟨⟨π.toMeasure, hπ⟩, rfl⟩⟩
  refine ⟨⟨Topology.IsInducing.induced toProbMeasure, toProbMeasure_injective⟩, ?_⟩
  rw [hrange]
  exact TauCeti.isClosed_setOfPred_isCoupling unitUniformProbMeasure unitUniformProbMeasure

/-- The weak topology on `Permuton` is Hausdorff (`T2Space`). -/
instance instT2Space : T2Space Permuton :=
  isClosedEmbedding_toProbMeasure.isEmbedding.t2Space

/-- **Weak compactness of permutons**: `Permuton` is a compact topological space under the weak
topology. -/
instance instCompactSpace : CompactSpace Permuton := by
  rw [← isCompact_univ_iff]
  have hcomp : IsCompact (Set.range toProbMeasure) := by
    have hrange : Set.range toProbMeasure =
        {π : ProbabilityMeasure (ℝ × ℝ) |
          TauCeti.IsCoupling π.toMeasure unitUniformProbMeasure.toMeasure
            unitUniformProbMeasure.toMeasure} := by
      ext π
      exact ⟨fun ⟨μ, hμ⟩ ↦ hμ ▸ μ.isPermuton, fun hπ ↦ ⟨⟨π.toMeasure, hπ⟩, rfl⟩⟩
    rw [hrange]
    exact TauCeti.isCompact_setOfPred_isCoupling_of_polishSpace
      unitUniformProbMeasure unitUniformProbMeasure
  rw [isClosedEmbedding_toProbMeasure.isEmbedding.isCompact_iff, Set.image_univ]
  exact hcomp

/-- Convergence of a net of permutons in the weak topology is equivalent to convergence of the
integrals of all bounded continuous functions on `ℝ × ℝ`. -/
theorem tendsto_iff_forall_integral_tendsto {ι : Type*} {F : Filter ι}
    {μs : ι → Permuton} {μ : Permuton} :
    Tendsto μs F (𝓝 μ) ↔
      ∀ f : (ℝ × ℝ) →ᵇ ℝ,
        Tendsto (fun i ↦ ∫ x, f x ∂(μs i).toMeasure) F (𝓝 (∫ x, f x ∂μ.toMeasure)) := by
  rw [isClosedEmbedding_toProbMeasure.isInducing.tendsto_nhds_iff,
    ProbabilityMeasure.tendsto_iff_forall_integral_tendsto]
  rfl

/-! ### 3. Sklar Equivalence Between Bivariate Copulas and Permutons -/

/-- Canonical **Sklar equivalence** `Copula ≃ Permuton` sending each bivariate copula `C` to
`⟨C.measure, C.isCoupling_measure⟩` and extracting `sklarCopula μ.toMeasure` in the inverse
direction. -/
def ofCopula : Copula ≃ Permuton where
  toFun C := ⟨C.measure, C.isCoupling_measure⟩
  invFun μ := sklarCopula μ.toMeasure
  left_inv C := Copula.sklarCopula_measure C
  right_inv μ := Permuton.ext <| by
    refine eq_of_jointCdf_eq fun x y ↦ ?_
    rw [Copula.jointCdf_measure, Copula.cdf_def, jointCdf_eq_sklarCopula,
      μ.fst_toMeasure, μ.snd_toMeasure, cdfUnit_unitUniformMeasure, cdfUnit_unitUniformMeasure]

@[simp, grind =]
theorem ofCopula_apply_toMeasure (C : Copula) : (ofCopula C).toMeasure = C.measure := by rfl

@[simp, grind =]
theorem ofCopula_symm_apply (μ : Permuton) : ofCopula.symm μ = sklarCopula μ.toMeasure := by rfl

/-- The bivariate CDF of a permuton `μ` coincides with `(ofCopula.symm μ).cdf`. -/
theorem jointCdf_toMeasure (μ : Permuton) (x y : ℝ) :
    jointCdf μ.toMeasure x y = (ofCopula.symm μ).cdf x y := by
  conv_lhs =>
    rw [← ofCopula.apply_symm_apply μ, ofCopula_apply_toMeasure, Copula.jointCdf_measure]

/-! ### 4. Canonical Permutons, Symmetries, and Convex Mixtures -/

/-- Reflection `u ↦ 1 - u` preserves `unitUniformMeasure`. -/
theorem unitUniformMeasure_map_one_sub :
    unitUniformMeasure.map (fun x : ℝ ↦ 1 - x) = unitUniformMeasure := by
  have hmeas : Measurable (fun x : ℝ ↦ 1 - x) := by fun_prop
  have hpres : MeasurePreserving (fun x : ℝ ↦ 1 - x) volume volume :=
    Measure.measurePreserving_sub_left volume 1
  ext s hs
  rw [Measure.map_apply hmeas hs, unitUniformMeasure_def,
    Measure.restrict_apply (hs.preimage hmeas)]
  have hpre : (fun x : ℝ ↦ 1 - x) ⁻¹' s ∩ Set.Icc (0 : ℝ) 1 =
      (fun x : ℝ ↦ 1 - x) ⁻¹' (s ∩ Set.Icc (0 : ℝ) 1) := by
    ext x; simp only [mem_inter_iff, mem_preimage, mem_Icc, and_congr_right_iff]
    intro _; constructor <;> intro ⟨h0, h1⟩ <;> exact ⟨by linarith, by linarith⟩
  rw [hpre, ← Measure.map_apply hmeas (hs.inter measurableSet_Icc), hpres.map_eq,
    Measure.restrict_apply hs]

/-- The **identity (diagonal) permuton**, concentrated on the diagonal
`{(u, u) | u ∈ [0, 1]}`. -/
def id : Permuton where
  toMeasure := unitUniformMeasure.map (fun u : ℝ ↦ (u, u))
  isPermuton' := TauCeti.isCoupling_map_prodMk_of_measurePreserving
    (MeasurePreserving.id unitUniformMeasure) (MeasurePreserving.id unitUniformMeasure)

/-- Definitional unfolding of `Permuton.id`. -/
theorem id_def : Permuton.id.toMeasure = unitUniformMeasure.map (fun u : ℝ ↦ (u, u)) := by rfl

/-- The **anti-diagonal permuton**, concentrated on `{(u, 1 - u) | u ∈ [0, 1]}`. -/
def antiId : Permuton where
  toMeasure := unitUniformMeasure.map (fun u : ℝ ↦ (u, 1 - u))
  isPermuton' := TauCeti.isCoupling_map_prodMk_of_measurePreserving
    (MeasurePreserving.id unitUniformMeasure)
    ⟨measurable_const.sub measurable_id, unitUniformMeasure_map_one_sub⟩

/-- Definitional unfolding of `Permuton.antiId`. -/
theorem antiId_def :
    Permuton.antiId.toMeasure = unitUniformMeasure.map (fun u : ℝ ↦ (u, 1 - u)) := by rfl

/-- The **independence (uniform) permuton** `unitUniformMeasure.prod unitUniformMeasure`. -/
def indep : Permuton where
  toMeasure := unitUniformMeasure.prod unitUniformMeasure
  isPermuton' := TauCeti.isCoupling_prod unitUniformMeasure unitUniformMeasure

/-- Definitional unfolding of `Permuton.indep`. -/
theorem indep_def :
    Permuton.indep.toMeasure = unitUniformMeasure.prod unitUniformMeasure := by rfl

@[simp]
theorem ofCopula_indep : ofCopula Copula.indep = Permuton.indep :=
  Permuton.ext Copula.measure_indep

@[simp]
theorem ofCopula_frechetUpper : ofCopula Copula.frechetUpper = Permuton.id :=
  Permuton.ext Copula.measure_frechetUpper

@[simp]
theorem ofCopula_frechetLower : ofCopula Copula.frechetLower = Permuton.antiId :=
  Permuton.ext Copula.measure_frechetLower

/-- Coordinate **transpose** `μ.swap` obtained by pushing forward along `Prod.swap`. -/
def swap (μ : Permuton) : Permuton where
  toMeasure := μ.toMeasure.map Prod.swap
  isPermuton' := μ.isPermuton.swap

@[simp, grind =]
theorem toMeasure_swap (μ : Permuton) : μ.swap.toMeasure = μ.toMeasure.map Prod.swap := by rfl

@[simp]
theorem swap_swap (μ : Permuton) : μ.swap.swap = μ := Permuton.ext <| by
  rw [toMeasure_swap, toMeasure_swap, Measure.map_map measurable_swap measurable_swap,
    Prod.swap_swap_eq, Measure.map_id]

@[simp]
theorem swap_id : Permuton.id.swap = Permuton.id := Permuton.ext <| by
  have hm : Measurable (fun u : ℝ ↦ (u, u)) := by fun_prop
  rw [toMeasure_swap, id_def, Measure.map_map measurable_swap hm]
  rfl

@[simp]
theorem swap_antiId : Permuton.antiId.swap = Permuton.antiId := Permuton.ext <| by
  have hm1 : Measurable (fun u : ℝ ↦ 1 - u) := by fun_prop
  have hm : Measurable (fun u : ℝ ↦ (u, 1 - u)) := by fun_prop
  rw [toMeasure_swap, antiId_def, Measure.map_map measurable_swap hm]
  have hcomp : (Prod.swap ∘ fun u : ℝ ↦ (u, 1 - u)) =
      (fun v : ℝ ↦ (v, 1 - v)) ∘ (fun u ↦ 1 - u) := funext fun u ↦ by simp
  rw [hcomp, ← Measure.map_map hm hm1, unitUniformMeasure_map_one_sub]

@[simp]
theorem swap_indep : Permuton.indep.swap = Permuton.indep := Permuton.ext <| by
  rw [toMeasure_swap, indep_def, Measure.prod_swap]

@[simp]
theorem ofCopula_swap (C : Copula) : ofCopula C.swap = (ofCopula C).swap := by
  apply ofCopula.symm.injective
  rw [Equiv.symm_apply_apply]
  ext u v
  have hmeas : MeasurableSet
      {z : ℝ × ℝ |
        cdf (C.measure.map Prod.swap).fst z.1 ≤ (u : ℝ) ∧
        cdf (C.measure.map Prod.swap).snd z.2 ≤ (v : ℝ)} :=
    (measurableSet_le ((monotone_cdf _).measurable.comp measurable_fst) measurable_const).inter
      (measurableSet_le ((monotone_cdf _).measurable.comp measurable_snd) measurable_const)
  rw [ofCopula_symm_apply, sklarCopula_apply, toMeasure_swap, ofCopula_apply_toMeasure,
    map_measureReal_apply measurable_swap hmeas, Copula.swap_apply,
    Measure.fst_map_swap, Measure.snd_map_swap, C.fst_measure, C.snd_measure]
  have hset : Prod.swap ⁻¹' {z : ℝ × ℝ |
        cdf unitUniformMeasure z.1 ≤ (u : ℝ) ∧ cdf unitUniformMeasure z.2 ≤ (v : ℝ)} =
      {z : ℝ × ℝ |
        cdf C.measure.fst z.1 ≤ (v : ℝ) ∧ cdf C.measure.snd z.2 ≤ (u : ℝ)} := by
    ext ⟨x, y⟩; rw [C.fst_measure, C.snd_measure]; simp [and_comm]
  rw [hset, ← sklarCopula_apply C.measure v u, C.sklarCopula_measure]

/-- **Horizontal reflection** `μ.reflectFst` pushing forward along `(x, y) ↦ (1 - x, y)`. -/
def reflectFst (μ : Permuton) : Permuton where
  toMeasure := μ.toMeasure.map (fun p : ℝ × ℝ ↦ (1 - p.1, p.2))
  isPermuton' := by
    have hm1 : Measurable (fun u : ℝ ↦ 1 - u) := by fun_prop
    have hc := μ.isPermuton.map hm1 measurable_id
    rw [unitUniformMeasure_map_one_sub, Measure.map_id] at hc
    exact hc

@[simp, grind =]
theorem toMeasure_reflectFst (μ : Permuton) :
    μ.reflectFst.toMeasure = μ.toMeasure.map (fun p : ℝ × ℝ ↦ (1 - p.1, p.2)) := by rfl

/-- **Vertical reflection** `μ.reflectSnd` pushing forward along `(x, y) ↦ (x, 1 - y)`. -/
def reflectSnd (μ : Permuton) : Permuton where
  toMeasure := μ.toMeasure.map (fun p : ℝ × ℝ ↦ (p.1, 1 - p.2))
  isPermuton' := by
    have hm1 : Measurable (fun u : ℝ ↦ 1 - u) := by fun_prop
    have hc := μ.isPermuton.map measurable_id hm1
    rw [unitUniformMeasure_map_one_sub, Measure.map_id] at hc
    exact hc

@[simp, grind =]
theorem toMeasure_reflectSnd (μ : Permuton) :
    μ.reflectSnd.toMeasure = μ.toMeasure.map (fun p : ℝ × ℝ ↦ (p.1, 1 - p.2)) := by rfl

@[simp]
theorem reflectFst_reflectFst (μ : Permuton) : μ.reflectFst.reflectFst = μ := Permuton.ext <| by
  have hm : Measurable (fun p : ℝ × ℝ ↦ (1 - p.1, p.2)) := by fun_prop
  rw [toMeasure_reflectFst, toMeasure_reflectFst, Measure.map_map hm hm]
  have hid : ((fun p : ℝ × ℝ ↦ (1 - p.1, p.2)) ∘ fun p : ℝ × ℝ ↦ (1 - p.1, p.2)) = _root_.id :=
    funext fun ⟨x, y⟩ ↦ by simp
  rw [hid, Measure.map_id]

@[simp]
theorem reflectSnd_reflectSnd (μ : Permuton) : μ.reflectSnd.reflectSnd = μ := Permuton.ext <| by
  have hm : Measurable (fun p : ℝ × ℝ ↦ (p.1, 1 - p.2)) := by fun_prop
  rw [toMeasure_reflectSnd, toMeasure_reflectSnd, Measure.map_map hm hm]
  have hid : ((fun p : ℝ × ℝ ↦ (p.1, 1 - p.2)) ∘ fun p : ℝ × ℝ ↦ (p.1, 1 - p.2)) = _root_.id :=
    funext fun ⟨x, y⟩ ↦ by simp
  rw [hid, Measure.map_id]

/-- Horizontal and vertical reflections of a permuton commute. -/
theorem reflectFst_reflectSnd (μ : Permuton) : μ.reflectFst.reflectSnd = μ.reflectSnd.reflectFst :=
  Permuton.ext <| by
    have hm1 : Measurable (fun p : ℝ × ℝ ↦ (1 - p.1, p.2)) := by fun_prop
    have hm2 : Measurable (fun p : ℝ × ℝ ↦ (p.1, 1 - p.2)) := by fun_prop
    rw [toMeasure_reflectSnd, toMeasure_reflectFst, toMeasure_reflectFst, toMeasure_reflectSnd,
      Measure.map_map hm2 hm1, Measure.map_map hm1 hm2]
    rfl

/-- Swapping coordinates conjugates horizontal reflection to vertical reflection. -/
theorem swap_reflectFst (μ : Permuton) : μ.reflectFst.swap = μ.swap.reflectSnd :=
  Permuton.ext <| by
    have hm1 : Measurable (fun p : ℝ × ℝ ↦ (1 - p.1, p.2)) := by fun_prop
    have hm2 : Measurable (fun p : ℝ × ℝ ↦ (p.1, 1 - p.2)) := by fun_prop
    rw [toMeasure_swap, toMeasure_reflectFst, toMeasure_reflectSnd, toMeasure_swap,
      Measure.map_map measurable_swap hm1, Measure.map_map hm2 measurable_swap]
    rfl

/-- Swapping coordinates conjugates vertical reflection to horizontal reflection. -/
theorem swap_reflectSnd (μ : Permuton) : μ.reflectSnd.swap = μ.swap.reflectFst := by
  have h := swap_reflectFst μ.swap
  rw [swap_swap] at h
  exact (congrArg Permuton.swap h).symm.trans (by simp [swap_swap])

@[simp]
theorem reflectSnd_id : Permuton.id.reflectSnd = Permuton.antiId := Permuton.ext <| by
  have hm : Measurable (fun p : ℝ × ℝ ↦ (p.1, 1 - p.2)) := by fun_prop
  have hm2 : Measurable (fun u : ℝ ↦ (u, u)) := by fun_prop
  rw [toMeasure_reflectSnd, id_def, antiId_def, Measure.map_map hm hm2]
  rfl

@[simp]
theorem reflectSnd_antiId : Permuton.antiId.reflectSnd = Permuton.id := by
  rw [← reflectSnd_id, reflectSnd_reflectSnd]

@[simp]
theorem reflectFst_id : Permuton.id.reflectFst = Permuton.antiId := by
  calc Permuton.id.reflectFst = Permuton.id.swap.reflectFst := by rw [swap_id]
    _ = Permuton.id.reflectSnd.swap := (swap_reflectSnd Permuton.id).symm
    _ = Permuton.antiId := by rw [reflectSnd_id, swap_antiId]

@[simp]
theorem reflectFst_antiId : Permuton.antiId.reflectFst = Permuton.id := by
  rw [← reflectFst_id, reflectFst_reflectFst]

@[simp]
theorem reflectFst_indep : Permuton.indep.reflectFst = Permuton.indep := Permuton.ext <| by
  have hm1 : Measurable (fun u : ℝ ↦ 1 - u) := by fun_prop
  have h := Measure.map_prod_map unitUniformMeasure unitUniformMeasure hm1 measurable_id
  rw [unitUniformMeasure_map_one_sub, Measure.map_id] at h
  exact h.symm

@[simp]
theorem reflectSnd_indep : Permuton.indep.reflectSnd = Permuton.indep := Permuton.ext <| by
  have hm1 : Measurable (fun u : ℝ ↦ 1 - u) := by fun_prop
  have h := Measure.map_prod_map unitUniformMeasure unitUniformMeasure measurable_id hm1
  rw [unitUniformMeasure_map_one_sub, Measure.map_id] at h
  exact h.symm

/-- **Convex mixture** `(1 - t) μ₁ + t μ₂` of two permutons for `t ∈ unitInterval`. -/
def mix (t : unitInterval) (μ₁ μ₂ : Permuton) : Permuton where
  toMeasure := ENNReal.ofReal (1 - (t : ℝ)) • μ₁.toMeasure + ENNReal.ofReal (t : ℝ) • μ₂.toMeasure
  isPermuton' := by
    let a : NNReal := ⟨1 - (t : ℝ), unitInterval.one_sub_nonneg t⟩
    let b : NNReal := ⟨(t : ℝ), unitInterval.nonneg t⟩
    have hab : a + b = 1 := NNReal.coe_injective (sub_add_cancel (1 : ℝ) (t : ℝ))
    have h := μ₁.isPermuton.smul_add_smul μ₂.isPermuton hab
    have ha : ENNReal.ofReal (1 - (t : ℝ)) = (a : ENNReal) :=
      ENNReal.ofReal_eq_coe_nnreal (unitInterval.one_sub_nonneg t)
    have hb : ENNReal.ofReal (t : ℝ) = (b : ENNReal) :=
      ENNReal.ofReal_eq_coe_nnreal (unitInterval.nonneg t)
    rw [isPermuton_def, ha, hb]
    exact h

@[simp, grind =]
theorem toMeasure_mix (t : unitInterval) (μ₁ μ₂ : Permuton) :
    (mix t μ₁ μ₂).toMeasure =
      ENNReal.ofReal (1 - (t : ℝ)) • μ₁.toMeasure + ENNReal.ofReal (t : ℝ) • μ₂.toMeasure := by
  rfl

@[simp]
theorem mix_zero (μ₁ μ₂ : Permuton) : mix 0 μ₁ μ₂ = μ₁ := Permuton.ext <| by simp

@[simp]
theorem mix_one (μ₁ μ₂ : Permuton) : mix 1 μ₁ μ₂ = μ₂ := Permuton.ext <| by simp

@[simp]
theorem mix_self (t : unitInterval) (μ : Permuton) : mix t μ μ = μ := Permuton.ext <| by
  rw [toMeasure_mix, ← add_smul, ← ENNReal.ofReal_add (unitInterval.one_sub_nonneg t)
    (unitInterval.nonneg t), sub_add_cancel, ENNReal.ofReal_one, one_smul]

@[simp]
theorem ofCopula_mix (t : unitInterval) (C₁ C₂ : Copula) :
    ofCopula (Copula.mix t C₁ C₂) = mix t (ofCopula C₁) (ofCopula C₂) := by
  refine Permuton.ext (eq_of_jointCdf_eq fun x y ↦ ?_)
  rw [ofCopula_apply_toMeasure, Copula.jointCdf_measure, Copula.cdf_def, Copula.mix_apply,
    toMeasure_mix, jointCdf_def, measureReal_def, add_apply, smul_apply, smul_apply,
    smul_eq_mul, smul_eq_mul,
    ENNReal.toReal_add (ENNReal.mul_ne_top ENNReal.ofReal_ne_top (measure_ne_top _ _))
      (ENNReal.mul_ne_top ENNReal.ofReal_ne_top (measure_ne_top _ _)),
    ENNReal.toReal_mul, ENNReal.toReal_mul, ENNReal.toReal_ofReal (unitInterval.one_sub_nonneg t),
    ENNReal.toReal_ofReal (unitInterval.nonneg t), ← measureReal_def, ← measureReal_def,
    ← jointCdf_def, ← jointCdf_def, ofCopula_apply_toMeasure, ofCopula_apply_toMeasure,
    Copula.jointCdf_measure, Copula.jointCdf_measure, Copula.cdf_def, Copula.cdf_def]

end Permuton

/-! ### 5. Non-Vacuity and Negative Witnesses -/

/-- Distinctness witness on `Permuton`: `Permuton.id ≠ Permuton.indep`. -/
theorem permuton_id_ne_indep : Permuton.id ≠ Permuton.indep := fun h ↦ by
  have h1 := congrArg (fun μ : Permuton ↦ Permuton.ofCopula.symm μ) h
  simp only [← Permuton.ofCopula_frechetUpper, ← Permuton.ofCopula_indep,
    Equiv.symm_apply_apply] at h1
  exact Copula.indep_lt_frechetUpper.ne' h1

/-- `Permuton` is nontrivial, witnessed by `Permuton.id ≠ Permuton.indep`. -/
instance Permuton.instNontrivial : Nontrivial Permuton :=
  ⟨⟨Permuton.id, Permuton.indep, permuton_id_ne_indep⟩⟩

/-- Non-vacuity witness: there exists a Borel measure on `ℝ × ℝ` satisfying `IsPermuton`. -/
theorem exists_isPermuton : ∃ μ : Measure (ℝ × ℝ), IsPermuton μ :=
  ⟨Permuton.indep.toMeasure, Permuton.indep.isPermuton⟩

/-- Non-tautology witness: there exists a Borel probability measure on `ℝ × ℝ` supported on
`[0, 1] × [0, 1]` (even with uniform first marginal) that is not a permuton. -/
theorem exists_not_isPermuton :
    ∃ μ : Measure (ℝ × ℝ),
      IsProbabilityMeasure μ ∧ μ (Set.Icc (0 : ℝ) 1 ×ˢ Set.Icc (0 : ℝ) 1)ᶜ = 0 ∧
        μ.fst = unitUniformMeasure ∧ ¬ IsPermuton μ := by
  let f : ℝ → ℝ × ℝ := fun x ↦ (x, 1 / 2)
  let μ : Measure (ℝ × ℝ) := unitUniformMeasure.map f
  have hf : Measurable f := measurable_id.prodMk measurable_const
  have hprob : IsProbabilityMeasure μ :=
    (Measure.isProbabilityMeasure_map_iff hf.aemeasurable).mpr inferInstance
  have hsupp : μ (Set.Icc (0 : ℝ) 1 ×ˢ Set.Icc (0 : ℝ) 1)ᶜ = 0 := by
    change μ {p : ℝ × ℝ | ¬ (p.1 ∈ Set.Icc (0 : ℝ) 1 ∧ p.2 ∈ Set.Icc (0 : ℝ) 1)} = 0
    rw [← ae_iff]
    refine (ae_map_iff hf.aemeasurable
      (measurableSet_Icc.prod measurableSet_Icc)).mpr ?_
    filter_upwards [ae_mem_Icc_unitUniformMeasure] with x hx
    exact ⟨hx, ⟨by norm_num, by norm_num⟩⟩
  have hfst : μ.fst = unitUniformMeasure := by
    rw [Measure.fst, Measure.map_map measurable_fst hf]
    exact Measure.map_id
  refine ⟨μ, hprob, hsupp, hfst, fun hμ ↦ ?_⟩
  have hsnd : μ.snd = Measure.dirac (1 / 2 : ℝ) := by
    have hcomp : Prod.snd ∘ f = fun _ : ℝ ↦ (1 / 2 : ℝ) := rfl
    rw [Measure.snd, Measure.map_map measurable_snd hf, hcomp, Measure.map_const, measure_univ,
      one_smul]
  rw [hμ.snd_eq] at hsnd
  have h0 := congrArg (fun ν : Measure ℝ ↦ ν {(1 / 2 : ℝ)}) hsnd
  simp [measure_singleton] at h0

end ProbabilityTheory
