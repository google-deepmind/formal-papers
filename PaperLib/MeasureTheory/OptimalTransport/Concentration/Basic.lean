module

public import PaperLib.MeasureTheory.Function.KyFanMetric
public import Mathlib.MeasureTheory.Constructions.UnitInterval
public import Mathlib.MeasureTheory.Measure.LevyProkhorovMetric
public import TauCeti.MeasureTheory.OptimalTransport.Coupling
public import TauCeti.MeasureTheory.OptimalTransport.Duality.Basic

import Mathlib.MeasureTheory.Integral.Layercake
import Mathlib.MeasureTheory.Measure.Prokhorov
import TauCeti.MeasureTheory.Measure.UnitIntervalMap
import TauCeti.MeasureTheory.OptimalTransport.Duality.LowerSemicontinuous
import TauCeti.MeasureTheory.OptimalTransport.Existence.Basic

/-!
# Concentration Theory of Metric Measure Spaces

Gromov–Shioya concentration theory on canonical `Mathlib`, `TauCeti`, and `PaperLib` carriers:
partial/observable diameter, separation distance, $k$-Lévy families, box extended distance with
Strassen–Prokhorov weak-convergence control, observable extended distance, concentration to a
one-point space, and explicit two-point witnesses.
-/

@[expose] public section

noncomputable section

open Filter Set
open scoped BoundedContinuousFunction ENNReal NNReal Topology unitInterval

namespace MeasureTheory

/-! ### 1. Partial Diameter, Observable Diameter, and Lévy Families -/

section PartialAndObsDiam
variable {X : Type*} [PseudoEMetricSpace X] [MeasurableSpace X]

/-- The $\alpha$-partial extended diameter of $\mu$: infimum of `Metric.ediam A` over measurable
sets $A \subseteq X$ with $\alpha \le \mu(A)$. -/
def partialDiam (μ : Measure X) (α : ℝ≥0∞) : ℝ≥0∞ :=
  ⨅ (A : Set X) (_ : MeasurableSet A) (_ : α ≤ μ A), Metric.ediam A

/-- Definitional unfolding of `MeasureTheory.partialDiam`. -/
theorem partialDiam_def (μ : Measure X) (α : ℝ≥0∞) :
    partialDiam μ α = ⨅ (A : Set X) (_ : MeasurableSet A) (_ : α ≤ μ A), Metric.ediam A := rfl

/-- Any measurable set of mass at least $\alpha$ bounds `partialDiam μ α` above by `ediam`. -/
theorem partialDiam_le {μ : Measure X} {α : ℝ≥0∞} {A : Set X} (hA : MeasurableSet A)
    (hμA : α ≤ μ A) : partialDiam μ α ≤ Metric.ediam A := iInf₂_le_of_le A hA (iInf_le _ hμA)

/-- Monotonicity of `partialDiam` in the mass threshold. -/
theorem partialDiam_mono (μ : Measure X) : Monotone (partialDiam μ) :=
  fun _ _ hle ↦ le_iInf fun _ ↦ le_iInf fun hA ↦ le_iInf fun hμA ↦ partialDiam_le hA (hle.trans hμA)

/-- When $\alpha = 0$, the empty set witnesses `partialDiam μ 0 = 0`. -/
@[simp] theorem partialDiam_zero (μ : Measure X) : partialDiam μ 0 = 0 :=
  nonpos_iff_eq_zero.mp <| (partialDiam_le MeasurableSet.empty bot_le).trans_eq Metric.ediam_empty

/-- The $(1 - \kappa)$-observable extended diameter of $\mu$. -/
def obsDiam (μ : Measure X) (κ : ℝ≥0∞) : ℝ≥0∞ :=
  ⨆ (f : X → ℝ) (_ : LipschitzWith 1 f), partialDiam (μ.map f) (1 - κ)

/-- Any $1$-Lipschitz function bounds `obsDiam μ κ` from below. -/
theorem partialDiam_map_le_obsDiam {μ : Measure X} {κ : ℝ≥0∞} {f : X → ℝ} (hf : LipschitzWith 1 f) :
    partialDiam (μ.map f) (1 - κ) ≤ obsDiam μ κ :=
  le_iSup₂ (f := fun (g : X → ℝ) (_ : LipschitzWith 1 g) ↦ partialDiam (μ.map g) (1 - κ)) f hf

/-- Upper bound criterion for `MeasureTheory.obsDiam`. -/
theorem obsDiam_le {μ : Measure X} {κ c : ℝ≥0∞}
    (h : ∀ f : X → ℝ, LipschitzWith 1 f → partialDiam (μ.map f) (1 - κ) ≤ c) : obsDiam μ κ ≤ c :=
  iSup₂_le h

/-- `obsDiam μ` is antitone in $\kappa \in [0, \infty]$. -/
theorem obsDiam_antitone (μ : Measure X) : Antitone (obsDiam μ) :=
  fun _ _ hle ↦ iSup₂_mono fun f _ ↦ partialDiam_mono (μ.map f) (tsub_le_tsub_left hle 1)

/-- For $\kappa \ge 1$, `obsDiam μ κ = 0`. -/
theorem obsDiam_of_one_le (μ : Measure X) {κ : ℝ≥0∞} (hκ : 1 ≤ κ) : obsDiam μ κ = 0 :=
  nonpos_iff_eq_zero.mp <| obsDiam_le fun _ _ ↦ by rw [tsub_eq_zero_of_le hκ, partialDiam_zero]

/-- Total observable diameter $\inf_{\kappa > 0} \max(\kappa, \mathrm{ObsDiam}(\mu; -\kappa))$. -/
def obsDiamTotal (μ : Measure X) : ℝ≥0∞ := ⨅ (κ : ℝ≥0∞) (_ : 0 < κ), max κ (obsDiam μ κ)

/-- Every $\kappa > 0$ bounds `obsDiamTotal μ` above by `max κ (obsDiam μ κ)`. -/
theorem obsDiamTotal_le {μ : Measure X} {κ : ℝ≥0∞} (hκ : 0 < κ) :
    obsDiamTotal μ ≤ max κ (obsDiam μ κ) := iInf₂_le κ hκ

/-- `obsDiamTotal μ ≤ 1`. -/
theorem obsDiamTotal_le_one (μ : Measure X) : obsDiamTotal μ ≤ 1 :=
  (obsDiamTotal_le zero_lt_one).trans (by rw [obsDiam_of_one_le μ le_rfl, max_eq_left zero_le_one])

/-- A sequence of metric measure spaces is a *Lévy family* if `obsDiamTotal (μ n) → 0`. -/
def IsLevyFamily {X : ℕ → Type*} [∀ n, MetricSpace (X n)] [∀ n, MeasurableSpace (X n)]
    (μ : ∀ n, Measure (X n)) : Prop := Tendsto (fun n ↦ obsDiamTotal (μ n)) atTop (𝓝 0)

/-- `IsLevyFamily μ` iff `obsDiam (μ n) κ → 0` for every $\kappa > 0$. -/
theorem isLevyFamily_iff_forall_obsDiam {X : ℕ → Type*} [∀ n, MetricSpace (X n)]
    [∀ n, MeasurableSpace (X n)] {μ : ∀ n, Measure (X n)} :
    IsLevyFamily μ ↔ ∀ κ : ℝ≥0∞, 0 < κ → Tendsto (fun n ↦ obsDiam (μ n) κ) atTop (𝓝 0) := by
  refine ⟨fun h κ hκ ↦ ENNReal.tendsto_atTop_zero.mpr fun ε hε ↦ ?_,
    fun h ↦ ENNReal.tendsto_atTop_zero.mpr fun ε hε ↦
      let ⟨N, hN⟩ := eventually_atTop.mp <| (ENNReal.tendsto_nhds_zero.mp (h ε hε)) ε hε
      ⟨N, fun n hn ↦ (obsDiamTotal_le hε).trans (max_le le_rfl (hN n hn))⟩⟩
  set δ := min (min κ ε) 1; have hδ0 : 0 < δ := lt_min (lt_min hκ hε) zero_lt_one
  obtain ⟨N, hN⟩ := eventually_atTop.mp <|
    (ENNReal.tendsto_nhds_zero.mp h) (δ / 2) (ENNReal.div_pos hδ0.ne' ENNReal.ofNat_ne_top)
  refine ⟨N, fun n hn ↦ ?_⟩
  have hlt : obsDiamTotal (μ n) < δ := (hN n hn).trans_lt
    (ENNReal.half_lt_self hδ0.ne' (ne_top_of_le_ne_top ENNReal.one_ne_top (min_le_right _ _)))
  obtain ⟨κ', _, hmax⟩ := by simpa only [obsDiamTotal, iInf_lt_iff] using hlt
  exact (obsDiam_antitone (μ n) (((le_max_left _ _).trans_lt hmax).le.trans
    ((min_le_left _ _).trans (min_le_left _ _)))).trans
    (((le_max_right _ _).trans_lt hmax).le.trans ((min_le_left _ _).trans (min_le_right _ _)))
end PartialAndObsDiam

/-! ### 2. Separation Distance, Comparison with `obsDiam`, and $k$-Lévy Families -/

section SeparationDistance
variable {X : Type*} [PseudoEMetricSpace X]

/-- The infimum extended distance between two subsets $A, B \subseteq X$. -/
def setInfEdist (A B : Set X) : ℝ≥0∞ := ⨅ x ∈ A, ⨅ y ∈ B, edist x y

/-- Definitional unfolding of `MeasureTheory.setInfEdist`. -/
theorem setInfEdist_def (A B : Set X) :
    setInfEdist A B = ⨅ x ∈ A, ⨅ y ∈ B, edist x y := rfl

/-- Characterization of lower bounds on `MeasureTheory.setInfEdist`. -/
@[simp, grind =] theorem le_setInfEdist_iff {A B : Set X} {c : ℝ≥0∞} :
    c ≤ setInfEdist A B ↔ ∀ x ∈ A, ∀ y ∈ B, c ≤ edist x y := by simp only [setInfEdist, le_iInf_iff]

/-- Symmetry of `MeasureTheory.setInfEdist`. -/
theorem setInfEdist_comm (A B : Set X) : setInfEdist A B = setInfEdist B A := by
  refine le_antisymm ?_ ?_ <;> exact le_setInfEdist_iff.mpr fun x hx y hy ↦ by
    rw [edist_comm]; exact iInf₂_le_of_le y hy (iInf₂_le x hx)

/-- Every pair $(x, y) \in A \times B$ bounds `setInfEdist A B` above by `edist x y`. -/
theorem setInfEdist_le_edist {A B : Set X} {x y : X} (hx : x ∈ A) (hy : y ∈ B) :
    setInfEdist A B ≤ edist x y := iInf₂_le_of_le x hx (iInf₂_le y hy)

/-- `setInfEdist` between two singletons recovers `edist`. -/
@[simp] theorem setInfEdist_singleton (x y : X) : setInfEdist {x} {y} = edist x y := by
  simp [setInfEdist]

variable [MeasurableSpace X]

/-- The $(k+1)$-family separation distance $\mathrm{Sep}(\mu; \kappa_0, \dots, \kappa_k)$. -/
def separationDist {k : ℕ} (μ : Measure X) (κ : Fin (k + 1) → ℝ≥0∞) : ℝ≥0∞ :=
  ⨆ (A : Fin (k + 1) → Set X) (_ : ∀ i, MeasurableSet (A i)) (_ : ∀ i, κ i ≤ μ (A i)),
    ⨅ (i : Fin (k + 1)) (j : Fin (k + 1)) (_ : i ≠ j), setInfEdist (A i) (A j)

/-- Definitional unfolding of `MeasureTheory.separationDist`. -/
theorem separationDist_def {k : ℕ} (μ : Measure X) (κ : Fin (k + 1) → ℝ≥0∞) :
    separationDist μ κ =
      ⨆ (A : Fin (k + 1) → Set X) (_ : ∀ i, MeasurableSet (A i)) (_ : ∀ i, κ i ≤ μ (A i)),
        ⨅ (i : Fin (k + 1)) (j : Fin (k + 1)) (_ : i ≠ j), setInfEdist (A i) (A j) := rfl

/-- The two-set separation distance $\mathrm{Sep}(\mu; \kappa_0, \kappa_1)$. -/
def separationDist₂ (μ : Measure X) (κ₀ κ₁ : ℝ≥0∞) : ℝ≥0∞ :=
  ⨆ (A₀ : Set X) (_ : MeasurableSet A₀) (_ : κ₀ ≤ μ A₀)
    (A₁ : Set X) (_ : MeasurableSet A₁) (_ : κ₁ ≤ μ A₁), setInfEdist A₀ A₁

/-- Identification of `separationDist₂ μ κ₀ κ₁` with the $k = 1$ case of `separationDist`. -/
theorem separationDist₂_eq_separationDist (μ : Measure X) (κ₀ κ₁ : ℝ≥0∞) :
    separationDist₂ μ κ₀ κ₁ = separationDist (k := 1) μ ![κ₀, κ₁] :=
  le_antisymm (iSup_le fun A₀ ↦ iSup_le fun hA₀ ↦ iSup_le fun hμ₀ ↦
      iSup_le fun A₁ ↦ iSup_le fun hA₁ ↦ iSup_le fun hμ₁ ↦
      le_iSup_of_le ![A₀, A₁] <| le_iSup_of_le (Fin.forall_fin_two.mpr ⟨hA₀, hA₁⟩) <|
        le_iSup_of_le (Fin.forall_fin_two.mpr ⟨hμ₀, hμ₁⟩) <|
          le_iInf fun i ↦ le_iInf fun j ↦ le_iInf fun hij ↦ by
            fin_cases i <;> fin_cases j <;>
              first | exact absurd rfl hij | exact le_rfl | exact (setInfEdist_comm A₀ A₁).le)
    (iSup_le fun A ↦ iSup_le fun hA ↦ iSup_le fun hμ ↦
      ((iInf_le _ (0 : Fin 2)).trans ((iInf_le _ (1 : Fin 2)).trans (iInf_le _ (by decide)))).trans
        (le_iSup_of_le (A 0) <| le_iSup_of_le (hA 0) <| le_iSup_of_le (hμ 0) <|
          le_iSup_of_le (A 1) <| le_iSup_of_le (hA 1) <| le_iSup_of_le (hμ 1) le_rfl))

/-- Lower bound witness for `MeasureTheory.separationDist₂`. -/
theorem setInfEdist_le_separationDist₂ {μ : Measure X} {κ₀ κ₁ : ℝ≥0∞} {A₀ A₁ : Set X}
    (hA₀ : MeasurableSet A₀) (hμ₀ : κ₀ ≤ μ A₀) (hA₁ : MeasurableSet A₁) (hμ₁ : κ₁ ≤ μ A₁) :
    setInfEdist A₀ A₁ ≤ separationDist₂ μ κ₀ κ₁ :=
  le_iSup_of_le A₀ <| le_iSup_of_le hA₀ <| le_iSup_of_le hμ₀ <|
    le_iSup_of_le A₁ <| le_iSup_of_le hA₁ <| le_iSup_of_le hμ₁ le_rfl

/-- Upper bound criterion for `MeasureTheory.separationDist₂`. -/
theorem separationDist₂_le {μ : Measure X} {κ₀ κ₁ c : ℝ≥0∞}
    (h : ∀ A₀, MeasurableSet A₀ → κ₀ ≤ μ A₀ → ∀ A₁, MeasurableSet A₁ → κ₁ ≤ μ A₁ →
      setInfEdist A₀ A₁ ≤ c) : separationDist₂ μ κ₀ κ₁ ≤ c :=
  iSup_le fun A₀ ↦ iSup_le fun hA₀ ↦ iSup_le fun hμ₀ ↦
    iSup_le fun A₁ ↦ iSup_le fun hA₁ ↦ iSup_le fun hμ₁ ↦ h A₀ hA₀ hμ₀ A₁ hA₁ hμ₁

/-- `separationDist₂` is antitone in both arguments. -/
theorem separationDist₂_anti {μ : Measure X} {κ₀ κ₁ κ₀' κ₁' : ℝ≥0∞}
    (h₀ : κ₀' ≤ κ₀) (h₁ : κ₁' ≤ κ₁) : separationDist₂ μ κ₀ κ₁ ≤ separationDist₂ μ κ₀' κ₁' :=
  separationDist₂_le fun _ hA₀ hμ₀ _ hA₁ hμ₁ ↦
    setInfEdist_le_separationDist₂ hA₀ (h₀.trans hμ₀) hA₁ (h₁.trans hμ₁)

/-- Existence of a lower $\kappa$-quantile for a probability measure on $\mathbb{R}$. -/
private lemma exists_lower_quantile {ν : Measure ℝ} [IsProbabilityMeasure ν] {κ : ℝ≥0∞}
    (hκ0 : 0 < κ) (hκ1 : κ < 1) : ∃ a : ℝ, κ ≤ ν (Iic a) ∧ ν (Iio a) ≤ κ := by
  let S : Set ℝ := {t : ℝ | κ ≤ ν (Iic t)}
  have hS_ne : S.Nonempty := by
    have hlim : Tendsto (fun n : ℕ ↦ ν (Iic (n : ℝ))) atTop (𝓝 1) := by
      have hu : (⋃ n : ℕ, Iic (n : ℝ)) = univ :=
        eq_univ_of_forall fun x ↦ mem_iUnion.mpr (exists_nat_ge x)
      simpa only [Function.comp_def, hu, measure_univ] using tendsto_measure_iUnion_atTop (μ := ν)
        (fun _ _ h ↦ Iic_subset_Iic.mpr (Nat.cast_le.mpr h))
    exact let ⟨n, hn⟩ := (hlim.eventually (lt_mem_nhds hκ1)).exists; ⟨(n : ℝ), hn.le⟩
  have hS_bdd : BddBelow S := by
    have hlim : Tendsto (fun n : ℕ ↦ ν (Iic (-(n : ℝ)))) atTop (𝓝 0) := by
      have hi : (⋂ n : ℕ, Iic (-(n : ℝ))) = ∅ := eq_empty_of_forall_notMem fun x hx ↦
        let ⟨n, hn⟩ := exists_nat_gt (-x); by linarith [show x ≤ -(n : ℝ) from mem_iInter.mp hx n]
      simpa only [Function.comp_def, hi, measure_empty] using tendsto_measure_iInter_atTop (μ := ν)
        (fun _ ↦ measurableSet_Iic.nullMeasurableSet)
        (fun _ _ h ↦ Iic_subset_Iic.mpr (neg_le_neg (Nat.cast_le.mpr h))) ⟨0, by simp⟩
    obtain ⟨n, hn⟩ := (hlim.eventually (gt_mem_nhds hκ0)).exists
    exact ⟨-(n : ℝ), fun t ht ↦ le_of_not_gt fun hlt ↦
      (not_le.mpr hn) (ht.trans (measure_mono (Iic_subset_Iic.mpr hlt.le)))⟩
  have hinv : Antitone (fun n : ℕ ↦ (1 : ℝ) / (n + 1)) :=
    fun _ _ hmn ↦ one_div_le_one_div_of_le (by positivity) (by gcongr)
  refine ⟨sInf S, ?_, ?_⟩
  · choose t htS hta using fun n : ℕ ↦
      Real.lt_sInf_add_pos hS_ne (by positivity : (0 : ℝ) < 1 / (n + 1))
    have hIic : Iic (sInf S) = ⋂ n : ℕ, Iic (sInf S + 1 / (n + 1)) := by
      ext x; simp only [mem_Iic, mem_iInter]
      exact ⟨fun hx n ↦ by linarith [show (0 : ℝ) < 1 / (n + 1) by positivity], fun hx ↦
        le_of_forall_pos_le_add fun ε hε ↦
          let ⟨n, _⟩ := exists_nat_one_div_lt hε; by linarith [hx n]⟩
    exact ge_of_tendsto (hIic ▸ tendsto_measure_iInter_atTop (μ := ν)
      (fun _ ↦ measurableSet_Iic.nullMeasurableSet)
      (fun _ _ hmn ↦ Iic_subset_Iic.mpr (by linarith [hinv hmn])) ⟨0, by simp⟩)
      (Eventually.of_forall fun n ↦ (htS n).trans (measure_mono (Iic_subset_Iic.mpr (hta n).le)))
  · have hIio : Iio (sInf S) = ⋃ n : ℕ, Iic (sInf S - 1 / (n + 1)) := by
      ext x; simp only [mem_Iio, mem_iUnion, mem_Iic]
      exact ⟨fun hx ↦ let ⟨n, _⟩ := exists_nat_one_div_lt (sub_pos.mpr hx); ⟨n, by linarith⟩,
        fun ⟨n, _⟩ ↦ by linarith [show (0 : ℝ) < 1 / (n + 1) by positivity]⟩
    exact hIio ▸ le_of_tendsto (tendsto_measure_iUnion_atTop (μ := ν)
      (fun _ _ hmn ↦ Iic_subset_Iic.mpr (by linarith [hinv hmn]))) (Eventually.of_forall fun n ↦
        le_of_not_gt fun hgt ↦ by linarith [csInf_le hS_bdd hgt.le,
          show (0 : ℝ) < 1 / (n + 1) by positivity])

/-- **Gromov–Shioya comparison (upper bound)**: `obsDiam μ (2 * κ) ≤ separationDist₂ μ κ κ`. -/
theorem obsDiam_two_mul_le_separationDist₂ [OpensMeasurableSpace X] (μ : Measure X)
    [IsProbabilityMeasure μ] {κ : ℝ≥0∞} (hκ : 0 < κ) :
    obsDiam μ (2 * κ) ≤ separationDist₂ μ κ κ := by
  by_cases h2κ : 1 ≤ 2 * κ; · rw [obsDiam_of_one_le μ h2κ]; exact bot_le
  have hκ1 : κ < 1 := lt_of_le_of_lt (by rw [two_mul]; exact le_self_add) (not_le.mp h2κ)
  refine obsDiam_le fun f hf ↦ ?_; have hfm : Measurable f := hf.continuous.measurable
  obtain ⟨a, ha_ge, ha_lt⟩ := exists_lower_quantile (ν := μ.map f) hκ hκ1
  obtain ⟨b', hb'_ge, hb'_lt⟩ := exists_lower_quantile (ν := (μ.map f).map Neg.neg) hκ hκ1
  have hb_ge : κ ≤ (μ.map f) (Ici (-b')) := by
    rwa [Measure.map_apply measurable_neg measurableSet_Iic,
      show (Neg.neg : ℝ → ℝ) ⁻¹' Iic b' = Ici (-b') by ext x; simp] at hb'_ge
  have hb_gt : (μ.map f) (Ioi (-b')) ≤ κ := by
    rwa [Measure.map_apply measurable_neg measurableSet_Iio,
      show (Neg.neg : ℝ → ℝ) ⁻¹' Iio b' = Ioi (-b') by ext x; simp] at hb'_lt
  have hIcc : 1 - 2 * κ ≤ (μ.map f) (Icc a (-b')) := tsub_le_iff_right.mpr <| by
    rw [← measure_univ (μ := μ.map f), ← measure_add_measure_compl measurableSet_Icc,
      show (Icc a (-b'))ᶜ = Iio a ∪ Ioi (-b') by
        ext x; simp only [mem_compl_iff, mem_Icc, not_and_or, not_le, mem_union, mem_Iio, mem_Ioi]]
    exact add_le_add le_rfl <|
      (measure_union_le _ _).trans (by rw [two_mul]; exact add_le_add ha_lt hb_gt)
  have hdiam : Metric.ediam (Icc a (-b')) ≤ ENNReal.ofReal (-b' - a) :=
    Metric.ediam_le fun _ hx _ hy ↦ by
      rw [edist_dist, Real.dist_eq]
      exact ENNReal.ofReal_le_ofReal
        (abs_sub_le_iff.mpr ⟨by linarith [hx.2, hy.1], by linarith [hx.1, hy.2]⟩)
  have hsep : ENNReal.ofReal (-b' - a) ≤ setInfEdist (f ⁻¹' Iic a) (f ⁻¹' Ici (-b')) :=
    le_setInfEdist_iff.mpr fun x hx y hy ↦ by
      have h1 : ENNReal.ofReal (-b' - a) ≤ edist (f x) (f y) := by
        rw [edist_dist, Real.dist_eq]
        exact ENNReal.ofReal_le_ofReal ((by
          linarith [show f x ≤ a from hx, show -b' ≤ f y from hy] : -b' - a ≤ -(f x - f y)).trans
          (neg_le_abs _))
      exact h1.trans (by simpa using hf.edist_le_mul x y)
  exact (partialDiam_le measurableSet_Icc hIcc).trans <| hdiam.trans <| hsep.trans <|
    setInfEdist_le_separationDist₂ (hfm measurableSet_Iic)
      (by rwa [Measure.map_apply hfm measurableSet_Iic] at ha_ge) (hfm measurableSet_Ici)
      (by rwa [Measure.map_apply hfm measurableSet_Ici] at hb_ge)
end SeparationDistance

section SeparationDistanceMetric

/-- **Gromov–Shioya comparison (lower bound)**: for $\kappa' < \kappa$,
`separationDist₂ μ κ κ ≤ obsDiam μ κ'`. -/
theorem separationDist₂_le_obsDiam {X : Type*} [PseudoMetricSpace X] [MeasurableSpace X]
    [OpensMeasurableSpace X] (μ : Measure X) [IsProbabilityMeasure μ] {κ κ' : ℝ≥0∞}
    (hκ' : κ' < κ) : separationDist₂ μ κ κ ≤ obsDiam μ κ' := by
  refine separationDist₂_le fun A₀ _ hμ₀ A₁ _ hμ₁ ↦ ?_
  have hA₀ne : A₀.Nonempty := nonempty_of_measure_ne_zero ((bot_le.trans_lt hκ').trans_le hμ₀).ne'
  have hf : LipschitzWith 1 (fun x : X ↦ Metric.infDist x A₀) := Metric.lipschitz_infDist_pt A₀
  have hfm : Measurable (fun x : X ↦ Metric.infDist x A₀) := hf.continuous.measurable
  refine (le_iInf fun B ↦ le_iInf fun hB ↦ le_iInf fun hμB ↦ ?_).trans
    (partialDiam_map_le_obsDiam hf)
  rw [Measure.map_apply hfm hB] at hμB
  have hcap : ∀ A : Set X, κ ≤ μ A → (A ∩ (fun x ↦ Metric.infDist x A₀) ⁻¹' B).Nonempty :=
    fun A hμA ↦ by
      by_contra hemp; rw [not_nonempty_iff_eq_empty] at hemp
      have h1lt : (1 : ℝ≥0∞) < κ + (1 - κ') :=
        (add_tsub_cancel_of_le (hκ'.trans_le (hμA.trans prob_le_one)).le).symm.trans_lt
          (ENNReal.add_lt_add_right (ne_top_of_le_ne_top ENNReal.one_ne_top tsub_le_self) hκ')
      exact (not_le.mpr h1lt) <| (add_le_add hμA hμB).trans <| by
        rw [← measure_union (disjoint_iff_inter_eq_empty.mpr hemp) (hfm hB)]; exact prob_le_one
  obtain ⟨x₀, hx₀A, hx₀B⟩ := hcap A₀ hμ₀; obtain ⟨x₁, hx₁A, hx₁B⟩ := hcap A₁ hμ₁
  refine le_trans ?_ (Metric.edist_le_ediam_of_mem hx₀B hx₁B)
  dsimp only; rw [Metric.infDist_zero_of_mem hx₀A, edist_dist, Real.dist_eq, zero_sub, abs_neg,
    abs_of_nonneg Metric.infDist_nonneg, Metric.infDist,
    ENNReal.ofReal_toReal (Metric.infEDist_ne_top hA₀ne), Metric.infEDist]
  exact le_iInf₂ fun y hy ↦ by rw [edist_comm]; exact setInfEdist_le_edist hy hx₁A

/-- A sequence of mm-spaces is a *$k$-Lévy family* if `separationDist (μ n) κ → 0` for all
strictly positive $\kappa : \mathrm{Fin}(k + 1) \to (0, \infty]$. -/
def IsKLevyFamily (k : ℕ) {X : ℕ → Type*} [∀ n, MetricSpace (X n)]
    [∀ n, MeasurableSpace (X n)] (μ : ∀ n, Measure (X n)) : Prop :=
  ∀ κ : Fin (k + 1) → ℝ≥0∞, (∀ i, 0 < κ i) → Tendsto (fun n ↦ separationDist (μ n) κ) atTop (𝓝 0)

/-- Definitional characterization of `MeasureTheory.IsKLevyFamily`. -/
theorem isKLevyFamily_iff {k : ℕ} {X : ℕ → Type*} [∀ n, MetricSpace (X n)]
    [∀ n, MeasurableSpace (X n)] {μ : ∀ n, Measure (X n)} :
    IsKLevyFamily k μ ↔
      ∀ κ : Fin (k + 1) → ℝ≥0∞, (∀ i, 0 < κ i) →
        Tendsto (fun n ↦ separationDist (μ n) κ) atTop (𝓝 0) := Iff.rfl

/-- A sequence of probability mm-spaces is a $1$-Lévy family iff it is a Lévy family. -/
theorem isKLevyFamily_one_iff_isLevyFamily {X : ℕ → Type*} [∀ n, MetricSpace (X n)]
    [∀ n, MeasurableSpace (X n)] [∀ n, OpensMeasurableSpace (X n)]
    {μ : ∀ n, Measure (X n)} [∀ n, IsProbabilityMeasure (μ n)] :
    IsKLevyFamily 1 μ ↔ IsLevyFamily μ := by
  rw [isLevyFamily_iff_forall_obsDiam]; refine ⟨fun h κ hκ ↦ ?_, fun h κ hκ ↦ ?_⟩
  · have hhalf : 0 < κ / 2 := ENNReal.div_pos hκ.ne' ENNReal.ofNat_ne_top
    have hsep := h ![κ / 2, κ / 2] (Fin.forall_fin_two.mpr ⟨hhalf, hhalf⟩)
    simp_rw [← separationDist₂_eq_separationDist] at hsep
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hsep (fun _ ↦ bot_le)
      fun n ↦ by simpa only [ENNReal.mul_div_cancel two_ne_zero ENNReal.ofNat_ne_top] using
        obsDiam_two_mul_le_separationDist₂ (μ n) hhalf
  · set m := min (κ 0) (κ 1); have hm : 0 < m := lt_min (hκ 0) (hκ 1)
    set m' := min (m / 2) (1 / 2)
    have hm'lt : m' < m := (eq_or_ne m ∞).elim
      (fun htop ↦ (min_le_right _ _).trans_lt
        (htop ▸ ENNReal.div_lt_top ENNReal.one_ne_top two_ne_zero))
      fun hfin ↦ (min_le_left _ _).trans_lt (ENNReal.half_lt_self hm.ne' hfin)
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds (h m' (lt_min
      (ENNReal.div_pos hm.ne' ENNReal.ofNat_ne_top) (by simp))) (fun _ ↦ bot_le) fun n ↦ ?_
    rw [show κ = ![κ 0, κ 1] from funext fun i ↦ by fin_cases i <;> rfl,
      ← separationDist₂_eq_separationDist]
    exact (separationDist₂_anti (min_le_left _ _) (min_le_right _ _)).trans
      (separationDist₂_le_obsDiam (μ n) hm'lt)
end SeparationDistanceMetric

/-! ### 3. Box Extended Distance, Coupling Bound, and Strassen–Prokhorov Comparison -/

section BoxEDist
variable {X Y : Type*} [PseudoEMetricSpace X] [MeasurableSpace X]
  [PseudoEMetricSpace Y] [MeasurableSpace Y]

/-- Gromov's box extended distance $\Box(\mu, \nu) \in [0, \infty]$ between $\mu$ and $\nu$. -/
def boxEDist (μ : Measure X) (ν : Measure Y) : ℝ≥0∞ :=
  ⨅ (ε : ℝ≥0∞) (φ : I → X) (ψ : I → Y) (_ : MeasurePreserving φ volume μ)
    (_ : MeasurePreserving ψ volume ν) (I₀ : Set I) (_ : MeasurableSet I₀)
    (_ : 1 - ε ≤ volume I₀)
    (_ : ∀ s ∈ I₀, ∀ t ∈ I₀,
      max (edist (φ s) (φ t) - edist (ψ s) (ψ t)) (edist (ψ s) (ψ t) - edist (φ s) (φ t)) ≤ ε), ε

/-- Upper bound witness introduction for `MeasureTheory.boxEDist`. -/
theorem boxEDist_le {μ : Measure X} {ν : Measure Y} {ε : ℝ≥0∞} {φ : I → X} {ψ : I → Y}
    (hφ : MeasurePreserving φ volume μ) (hψ : MeasurePreserving ψ volume ν)
    {I₀ : Set I} (hI₀ : MeasurableSet I₀) (hvol : 1 - ε ≤ volume I₀)
    (hdist : ∀ s ∈ I₀, ∀ t ∈ I₀,
      max (edist (φ s) (φ t) - edist (ψ s) (ψ t)) (edist (ψ s) (ψ t) - edist (φ s) (φ t)) ≤ ε) :
    boxEDist μ ν ≤ ε :=
  iInf_le_of_le ε <| iInf_le_of_le φ <| iInf_le_of_le ψ <| iInf_le_of_le hφ <|
    iInf_le_of_le hψ <| iInf_le_of_le I₀ <| iInf_le_of_le hI₀ <| iInf_le_of_le hvol <|
    iInf_le _ hdist

/-- Symmetry of `MeasureTheory.boxEDist`. -/
theorem boxEDist_comm (μ : Measure X) (ν : Measure Y) : boxEDist μ ν = boxEDist ν μ := by
  refine le_antisymm ?_ ?_ <;>
    exact le_iInf fun _ ↦ le_iInf fun _ ↦ le_iInf fun _ ↦ le_iInf fun hψ ↦ le_iInf fun hφ ↦
      le_iInf fun _ ↦ le_iInf fun hI₀ ↦ le_iInf fun hvol ↦ le_iInf fun hdist ↦
        boxEDist_le hφ hψ hI₀ hvol fun s hs t ht ↦ by rw [max_comm]; exact hdist s hs t ht

/-- Every standard Borel probability measure is at box distance `0` from itself. -/
@[simp] theorem boxEDist_self [StandardBorelSpace X] (μ : Measure X) [IsProbabilityMeasure μ] :
    boxEDist μ μ = 0 :=
  let ⟨_, hφ⟩ := Measure.exists_measurePreserving_from_unitInterval μ
  nonpos_iff_eq_zero.mp (boxEDist_le hφ hφ MeasurableSet.univ (by simp) fun _ _ _ _ ↦ by simp)

/-- Between any two standard Borel probability measures, `boxEDist μ ν ≤ 1`. -/
theorem boxEDist_le_one [StandardBorelSpace X] [StandardBorelSpace Y]
    (μ : Measure X) [IsProbabilityMeasure μ] (ν : Measure Y) [IsProbabilityMeasure ν] :
    boxEDist μ ν ≤ 1 :=
  let ⟨_, hφ⟩ := Measure.exists_measurePreserving_from_unitInterval μ
  let ⟨_, hψ⟩ := Measure.exists_measurePreserving_from_unitInterval ν
  boxEDist_le hφ hψ MeasurableSet.empty (by simp) (fun _ h ↦ h.elim)

/-- A measure-preserving isometry puts its source and target at box distance `0`. -/
theorem boxEDist_eq_zero_of_measurePreserving_isometry [StandardBorelSpace X]
    {μ : Measure X} [IsProbabilityMeasure μ] {ν : Measure Y} {f : X → Y}
    (hf_iso : Isometry f) (hf_mp : MeasurePreserving f μ ν) : boxEDist μ ν = 0 :=
  let ⟨_, hφ⟩ := Measure.exists_measurePreserving_from_unitInterval μ
  nonpos_iff_eq_zero.mp (boxEDist_le hφ (hf_mp.comp hφ) MeasurableSet.univ (by simp)
    fun _ _ _ _ ↦ by simp [hf_iso.edist_eq])

/-- **Coupling bound for box distance**: `boxEDist μ ν ≤ 2 * kyFanEDist π Prod.fst Prod.snd`. -/
theorem boxEDist_le_two_mul_kyFanEDist_coupling [StandardBorelSpace X]
    (hd : Measurable fun z : X × X ↦ edist z.1 z.2)
    {μ ν : Measure X} [IsProbabilityMeasure μ]
    {π : Measure (X × X)} (hπ : TauCeti.IsCoupling π μ ν) :
    boxEDist μ ν ≤ 2 * kyFanEDist π Prod.fst Prod.snd := by
  have : IsProbabilityMeasure π := hπ.isProbabilityMeasure
  obtain ⟨Φ, hΦ⟩ := Measure.exists_measurePreserving_from_unitInterval π
  set η := kyFanEDist π Prod.fst Prod.snd
  have hI₀_meas : MeasurableSet (Φ ⁻¹' {z | edist z.1 z.2 ≤ η}) :=
    hΦ.measurable (measurableSet_le hd measurable_const)
  have hvol : 1 - 2 * η ≤ volume (Φ ⁻¹' {z | edist z.1 z.2 ≤ η}) := tsub_le_iff_right.mpr <| by
    rw [← measure_univ (μ := (volume : Measure I)), ← measure_add_measure_compl hI₀_meas,
      show (Φ ⁻¹' {z : X × X | edist z.1 z.2 ≤ η})ᶜ = Φ ⁻¹' {z : X × X | η < edist z.1 z.2} by
        ext s; simp [not_le],
      hΦ.measure_preimage (measurableSet_lt measurable_const hd).nullMeasurableSet]
    exact add_le_add le_rfl <| (measure_edist_gt_le_kyFanEDist π Prod.fst Prod.snd).trans
      (by rw [two_mul]; exact le_self_add)
  refine boxEDist_le (hπ.measurePreserving_fst.comp hΦ) (hπ.measurePreserving_snd.comp hΦ)
    hI₀_meas hvol fun s hs t ht ↦ ?_
  have htri : ∀ a b c d : X, edist a c ≤ η → edist b d ≤ η → edist a b - edist c d ≤ 2 * η :=
    fun a b c d hac hbd ↦ tsub_le_iff_right.mpr <| (edist_triangle4 a c d b).trans <| by
      rw [edist_comm d b, two_mul, add_assoc, add_comm (edist c d), ← add_assoc]
      exact add_le_add (add_le_add hac hbd) le_rfl
  exact max_le (htri _ _ _ _ hs ht) (htri _ _ _ _ (by rwa [edist_comm]) (by rwa [edist_comm]))
end BoxEDist

section BoxEDistPolish

/-- Pushing a standard Borel probability measure forward along a measurable isometry preserves
`boxEDist`. -/
theorem boxEDist_map_isometry_left {X Y Z : Type*} [EMetricSpace X] [MeasurableSpace X]
    [StandardBorelSpace X] [PseudoEMetricSpace Y] [MeasurableSpace Y] [StandardBorelSpace Y]
    [PseudoEMetricSpace Z] [MeasurableSpace Z]
    {μ : Measure X} [IsProbabilityMeasure μ] {ν : Measure Z} {f : X → Y}
    (hf_iso : Isometry f) (hfm : Measurable f) : boxEDist (μ.map f) ν = boxEDist μ ν := by
  refine le_antisymm (le_iInf fun _ ↦ le_iInf fun _ ↦ le_iInf fun _ ↦ le_iInf fun hφ ↦
    le_iInf fun hψ ↦ le_iInf fun _ ↦ le_iInf fun hI₀ ↦ le_iInf fun hvol ↦ le_iInf fun hdist ↦
      boxEDist_le ((hfm.measurePreserving μ).comp hφ) hψ hI₀ hvol fun s hs t ht ↦ by
        simpa only [Function.comp_apply, hf_iso.edist_eq] using hdist s hs t ht) ?_
  have hemb := hfm.measurableEmbedding hf_iso.injective
  have hrange : MeasurableSet (range f) := hemb.measurableSet_range
  have : Nonempty X := nonempty_of_isProbabilityMeasure μ; classical
  let g : Y → X := fun y ↦ if h : y ∈ range f then h.choose else Classical.arbitrary X
  have hgf : ∀ x : X, g (f x) = x := fun x ↦ by
    have hx : f x ∈ range f := ⟨x, rfl⟩; simp only [g, hx, ↓reduceDIte]
    exact hf_iso.injective hx.choose_spec
  have hgm : Measurable g := fun s hs ↦ by
    rw [show g ⁻¹' s = (f '' s) ∪ (if Classical.arbitrary X ∈ s then (range f)ᶜ else ∅) by
      ext y; by_cases hy : y ∈ range f
      · obtain ⟨x, rfl⟩ := hy; simp only [mem_preimage, hgf, mem_union, mem_image,
          hf_iso.injective.eq_iff, exists_eq_right]; split_ifs <;> simp
      · have hno : ¬ ∃ x ∈ s, f x = y := fun ⟨x, _, hxy⟩ ↦ hy ⟨x, hxy⟩
        simp only [mem_preimage, g, hy, ↓reduceDIte, mem_union, mem_image]
        split_ifs with hmem <;> simp [hno, hy, hmem]]
    exact (hemb.measurableSet_image.mpr hs).union (by split_ifs <;> [exact hrange.compl; simp])
  have hgmp : MeasurePreserving g (μ.map f) μ :=
    ⟨hgm, by rw [Measure.map_map hgm hfm, show g ∘ f = id from funext hgf, Measure.map_id]⟩
  refine le_iInf fun _ ↦ le_iInf fun φ ↦ le_iInf fun _ ↦ le_iInf fun hφ ↦ le_iInf fun hψ ↦
    le_iInf fun I₀ ↦ le_iInf fun hI₀ ↦ le_iInf fun hvol ↦ le_iInf fun hdist ↦ ?_
  have hJ₀_vol : volume (I₀ ∩ φ ⁻¹' range f) = volume I₀ := le_antisymm
    (measure_mono inter_subset_left) <|
    (measure_mono (t := (I₀ ∩ φ ⁻¹' range f) ∪ (φ ⁻¹' range f)ᶜ) fun s hs ↦
      (em (s ∈ φ ⁻¹' range f)).imp (fun h ↦ ⟨hs, h⟩) id).trans <| (measure_union_le _ _).trans <| by
        rw [prob_compl_eq_one_sub (hφ.measurable hrange),
          hφ.measure_preimage hrange.nullMeasurableSet, Measure.map_apply hfm hrange,
          preimage_range, measure_univ, tsub_self, add_zero]
  refine boxEDist_le (hgmp.comp hφ) hψ (hI₀.inter (hφ.measurable hrange))
    (hJ₀_vol ▸ hvol) fun s hs t ht ↦ ?_
  obtain ⟨x, hx⟩ := hs.2; obtain ⟨y, hy⟩ := ht.2
  rw [show edist ((g ∘ φ) s) ((g ∘ φ) t) = edist (φ s) (φ t) by
    simp only [Function.comp_apply, ← hx, ← hy, hgf, hf_iso.edist_eq]]; exact hdist s hs.1 t ht.1

/-- Auxiliary Strassen dual inequality for the open-indicator cost `1_{d > r}` with radius `r` and
slack `η ≥ 0`. -/
theorem kantorovichDualValue_le_of_thickening {X : Type*} [PseudoMetricSpace X]
    [MeasurableSpace X] [OpensMeasurableSpace X]
    {μ ν : Measure X} [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    {r η : ℝ} (hη0 : 0 ≤ η)
    (hstr : ∀ A : Set X, MeasurableSet A → μ A ≤ ν (Metric.thickening r A) + ENNReal.ofReal η)
    {φ ψ : X →ᵇ ℝ}
    (hfeas : TauCeti.DualFeasible (fun z : X × X ↦
      ((({p : X × X | r < dist p.1 p.2}.indicator (1 : X × X → ℝ≥0∞)) z : ℝ≥0∞) : EReal)) φ ψ) :
    TauCeti.kantorovichDualValue μ ν φ ψ ≤ η := by
  have hfeas' : ∀ x y : X, φ x + ψ y ≤ if r < dist x y then (1 : ℝ) else 0 := fun x y ↦ by
    have h := hfeas.ofReal_add_le x y; by_cases hxy : r < dist x y <;> simpa [hxy] using h
  have : Nonempty X := nonempty_of_isProbabilityMeasure μ
  let M : ℝ := ⨆ x, φ x
  let f : X → ℝ := fun x ↦ max 0 (φ x - (M - 1)); let g : X → ℝ := fun y ↦ -(ψ y + (M - 1))
  have hf_cont : Continuous f := continuous_const.max (φ.continuous.sub continuous_const)
  have hf_le : ∀ x, f x ≤ 1 := fun x ↦ max_le zero_le_one (by
    linarith [le_ciSup (f := fun x ↦ φ x)
      ⟨‖φ‖, by rintro _ ⟨z, rfl⟩; exact (le_abs_self _).trans (φ.norm_coe_le_norm z)⟩ x])
  have hf_int : Integrable f μ := Integrable.of_bound hf_cont.aestronglyMeasurable 1
    (ae_of_all _ fun x ↦ by rw [Real.norm_of_nonneg (le_max_left _ _)]; exact hf_le x)
  have hg_nn : ∀ y, 0 ≤ g y := fun y ↦ by
    suffices ψ y ≤ 1 - M by dsimp only [g]; linarith
    refine le_of_forall_pos_le_add fun ε hε ↦ ?_
    obtain ⟨x, hx⟩ := exists_lt_of_lt_ciSup (f := fun x ↦ φ x) (by linarith : M - ε < M)
    have h1 := hfeas' x y; split_ifs at h1 <;> linarith
  have hg_int : Integrable g ν := ((ψ.integrable ν).add (integrable_const (M - 1))).neg
  have hthick : ∀ t : ℝ, 0 < t → Metric.thickening r {x | t ≤ f x} ⊆ {y | t ≤ g y} := by
    intro t ht y hy; obtain ⟨x, hx, hxy⟩ := Metric.mem_thickening_iff.mp hy
    have h0 := hfeas' x y
    simp only [not_lt.mpr (by rw [dist_comm]; exact hxy.le : dist x y ≤ r), ↓reduceIte] at h0
    have : t ≤ φ x - (M - 1) := (max_eq_right <| le_of_not_gt fun hneg ↦
      lt_irrefl 0 ((ht.trans_le hx).trans_eq (max_eq_left hneg.le))) ▸ hx
    dsimp only [g, mem_ofPred_eq]; linarith
  have hdual_le : TauCeti.kantorovichDualValue μ ν φ ψ ≤ ∫ x, f x ∂μ - ∫ y, g y ∂ν := by
    rw [TauCeti.kantorovichDualValue_def]
    have h1 : ∫ x, (φ x - (M - 1)) ∂μ = ∫ x, φ x ∂μ - (M - 1) := by
      simp [integral_sub (φ.integrable μ) (integrable_const _)]
    have h2 : ∫ y, g y ∂ν = -(∫ y, ψ y ∂ν + (M - 1)) := by
      rw [show g = fun y ↦ -(ψ y + (M - 1)) from rfl, integral_neg,
        integral_add (ψ.integrable ν) (integrable_const _)]; simp
    have h3 : ∫ x, (φ x - (M - 1)) ∂μ ≤ ∫ x, f x ∂μ :=
      integral_mono ((φ.integrable μ).sub (integrable_const _)) hf_int (fun _ ↦ le_max_right _ _)
    linarith
  have hf_cake := hf_int.integral_eq_integral_Ioc_meas_le (ae_of_all _ fun _ ↦ le_max_left _ _)
    (ae_of_all _ hf_le)
  have htm : ∀ (ρ : Measure X) [IsProbabilityMeasure ρ] (u : X → ℝ),
      AEStronglyMeasurable (fun t : ℝ ↦ ρ.real {x | t ≤ u x}) (volume.restrict (Ioi 0)) :=
    fun ρ _ u ↦ (Antitone.measurable fun _ _ h ↦ ENNReal.toReal_mono (measure_ne_top ρ _)
      (measure_mono fun _ hx ↦ h.trans hx)).aestronglyMeasurable
  have hg_cake : ∫ t in Ioc (0 : ℝ) 1, ν.real {y | t ≤ g y} ≤ ∫ y, g y ∂ν := by
    rw [hg_int.integral_eq_integral_meas_le (ae_of_all _ hg_nn)]
    exact setIntegral_mono_set ⟨htm ν g, lt_of_le_of_lt (lintegral_mono fun _ ↦ by
      rw [Real.eNorm_of_nonneg measureReal_nonneg, measureReal_def,
        ENNReal.ofReal_toReal (measure_ne_top ν _)])
      ((lintegral_eq_lintegral_meas_le ν (ae_of_all _ hg_nn) hg_int.aemeasurable) ▸
        hg_int.lintegral_lt_top)⟩
      (ae_of_all _ fun _ ↦ measureReal_nonneg) (Eventually.of_forall Ioc_subset_Ioi_self)
  have htIoc : ∀ (ρ : Measure X) [IsProbabilityMeasure ρ] (u : X → ℝ),
      IntegrableOn (fun t : ℝ ↦ ρ.real {x | t ≤ u x}) (Ioc 0 1) volume := fun ρ _ u ↦
    IntegrableOn.of_bound measure_Ioc_lt_top
      ((htm ρ u).mono_measure (Measure.restrict_mono Ioc_subset_Ioi_self le_rfl)) 1
      (ae_of_all _ fun _ ↦ by
        rw [Real.norm_of_nonneg measureReal_nonneg, measureReal_def]
        exact (ENNReal.toReal_mono ENNReal.one_ne_top prob_le_one).trans_eq ENNReal.toReal_one)
  have hint_le : ∫ t in Ioc (0 : ℝ) 1, μ.real {x | t ≤ f x} ≤
      (∫ t in Ioc (0 : ℝ) 1, ν.real {y | t ≤ g y}) + η := by
    refine (setIntegral_mono_on (htIoc μ f) ((htIoc ν g).add (integrableOn_const (by simp)))
      measurableSet_Ioc (g := fun t ↦ ν.real {y | t ≤ g y} + η) fun t ht ↦ ?_).trans_eq <| by
        rw [integral_add (htIoc ν g) (integrableOn_const (by simp)), setIntegral_const,
          Measure.real, Real.volume_Ioc, sub_zero, ENNReal.ofReal_one, ENNReal.toReal_one, one_smul]
    have h1 := ENNReal.toReal_mono (by finiteness)
      (hstr {x | t ≤ f x} (measurableSet_le measurable_const hf_cont.measurable))
    rw [ENNReal.toReal_add (measure_ne_top ν _) ENNReal.ofReal_ne_top,
      ENNReal.toReal_ofReal hη0] at h1
    have h2 : ν.real (Metric.thickening r {x | t ≤ f x}) ≤ ν.real {y | t ≤ g y} :=
      ENNReal.toReal_mono (measure_ne_top ν _) (measure_mono (hthick t ht.1))
    rw [measureReal_def] at h2 ⊢; linarith
  linarith

/-- **Strassen's coupling theorem via Kantorovich duality** on Polish $X$. -/
theorem exists_isCoupling_kyFanEDist_le_of_levyProkhorovEDist_lt {X : Type*} [MetricSpace X]
    [CompleteSpace X] [SecondCountableTopology X] [MeasurableSpace X] [BorelSpace X]
    {μ ν : Measure X} [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    {δ : ℝ≥0∞} (hLP : levyProkhorovEDist μ ν < δ) (hδtop : δ ≠ ∞) :
    ∃ π : Measure (X × X), TauCeti.IsCoupling π μ ν ∧ kyFanEDist π Prod.fst Prod.snd ≤ δ := by
  have : PolishSpace X := inferInstance
  have hδr0 : 0 < δ.toReal := ENNReal.toReal_pos (bot_le.trans_lt hLP).ne' hδtop
  have hU_open : IsOpen {z : X × X | δ.toReal < dist z.1 z.2} :=
    isOpen_lt continuous_const continuous_dist
  have hc_lsc : LowerSemicontinuous ({z : X × X | δ.toReal < dist z.1 z.2}.indicator
      (1 : X × X → ℝ≥0∞)) := hU_open.lowerSemicontinuous_indicator zero_le_one
  obtain ⟨π, hπopt⟩ := TauCeti.exists_isOptimalCoupling μ ν hc_lsc
  refine ⟨π, hπopt.toIsCoupling, kyFanEDist_le_iff.mpr ?_⟩
  rw [show {z : X × X | δ < edist z.1 z.2} = {z : X × X | δ.toReal < dist z.1 z.2} by
    ext z; simp only [mem_ofPred_eq, edist_dist]
    rw [← ENNReal.ofReal_toReal hδtop, ENNReal.ofReal_lt_ofReal_iff_of_nonneg hδr0.le,
      ENNReal.toReal_ofReal hδr0.le], ← lintegral_indicator_one hU_open.measurableSet]
  refine hπopt.lintegral_eq.le.trans <|
    (TauCeti.isLUB_ofReal_kantorovichDualValue_boundedContinuous_of_lowerSemicontinuous
      (μ := μ) (ν := ν) hc_lsc).2 fun _ ⟨φ, ψ, hfeas, hEq⟩ ↦ hEq ▸
    (ENNReal.ofReal_le_ofReal (kantorovichDualValue_le_of_thickening hδr0.le (fun A hA ↦ by
      rw [ENNReal.ofReal_toReal hδtop]; exact left_measure_le_of_levyProkhorovEDist_lt hLP hA)
      hfeas)).trans_eq (ENNReal.ofReal_toReal hδtop)

/-- **Box–Prokhorov inequality**: on Polish $X$, `boxEDist μ ν ≤ 2 * levyProkhorovEDist μ ν`. -/
theorem boxEDist_le_two_mul_levyProkhorovEDist {X : Type*} [MetricSpace X]
    [CompleteSpace X] [SecondCountableTopology X] [MeasurableSpace X] [BorelSpace X]
    (μ ν : Measure X) [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] :
    boxEDist μ ν ≤ 2 * levyProkhorovEDist μ ν := by
  have : PolishSpace X := inferInstance; have : StandardBorelSpace X := inferInstance
  refine ENNReal.le_of_forall_pos_le_add fun ε hε _ ↦ ?_
  have hLP_ne : levyProkhorovEDist μ ν ≠ ∞ := levyProkhorovEDist_ne_top μ ν
  have hε2 : (0 : ℝ≥0∞) < (ε : ℝ≥0∞) / 2 :=
    ENNReal.div_pos (by exact_mod_cast hε.ne') ENNReal.ofNat_ne_top
  obtain ⟨π, hπ, hkf⟩ := exists_isCoupling_kyFanEDist_le_of_levyProkhorovEDist_lt
    (ENNReal.lt_add_right hLP_ne hε2.ne') (by finiteness)
  exact (boxEDist_le_two_mul_kyFanEDist_coupling measurable_edist hπ).trans <|
    (mul_le_mul_right hkf 2).trans_eq <| by
      rw [mul_add, ENNReal.mul_div_cancel two_ne_zero ENNReal.ofNat_ne_top]

/-- **Weak convergence implies box convergence** on Polish $X$. -/
theorem tendsto_boxEDist_of_tendsto_probabilityMeasure {X : Type*} [MetricSpace X]
    [CompleteSpace X] [SecondCountableTopology X] [MeasurableSpace X] [BorelSpace X]
    {ι : Type*} {l : Filter ι} {μs : ι → ProbabilityMeasure X} {μ : ProbabilityMeasure X}
    (h : Tendsto μs l (𝓝 μ)) :
    Tendsto (fun i ↦ boxEDist (μs i : Measure X) (μ : Measure X)) l (𝓝 0) :=
  tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds (by
    have hLP : Tendsto (fun i ↦ levyProkhorovEDist (μs i : Measure X) (μ : Measure X)) l (𝓝 0) :=
      (show Tendsto (fun i ↦ ENNReal.ofReal
          (levyProkhorovDist (μs i : Measure X) (μ : Measure X))) l (𝓝 0) by
        simpa only [Function.comp_def, ENNReal.ofReal_zero,
          LevyProkhorov.dist_probabilityMeasure_def] using (ENNReal.continuous_ofReal.tendsto 0)
          |>.comp (tendsto_iff_dist_tendsto_zero.mp
            (((LevyProkhorov.continuous_ofMeasure_probabilityMeasure (Ω := X)).tendsto μ).comp h))
      ).congr fun i ↦ by
        rw [levyProkhorovDist, ENNReal.ofReal_toReal (levyProkhorovEDist_ne_top _ _)]
    simpa only [mul_zero] using ENNReal.Tendsto.const_mul hLP (Or.inr ENNReal.ofNat_ne_top))
    (fun _ ↦ bot_le) fun i ↦ boxEDist_le_two_mul_levyProkhorovEDist _ _
end BoxEDistPolish

/-! ### 4. Ky Fan Hausdorff Extended Distance and Observable Extended Distance -/

section ObsEDist

/-- Hausdorff extended distance for `kyFanEDist μ` on any measure space $(\alpha, \mu)$. -/
def kyFanHausdorffEDist {α : Type*} [MeasurableSpace α] (μ : Measure α) (A B : Set (α → ℝ)) :
    ℝ≥0∞ :=
  max (⨆ f ∈ A, ⨅ g ∈ B, kyFanEDist μ f g) (⨆ g ∈ B, ⨅ f ∈ A, kyFanEDist μ f g)

/-- Definitional unfolding of `MeasureTheory.kyFanHausdorffEDist`. -/
theorem kyFanHausdorffEDist_def {α : Type*} [MeasurableSpace α] (μ : Measure α)
    (A B : Set (α → ℝ)) :
    kyFanHausdorffEDist μ A B =
      max (⨆ f ∈ A, ⨅ g ∈ B, kyFanEDist μ f g) (⨆ g ∈ B, ⨅ f ∈ A, kyFanEDist μ f g) := rfl

/-- Self-distance law for `MeasureTheory.kyFanHausdorffEDist`. -/
@[simp] theorem kyFanHausdorffEDist_self {α : Type*} [MeasurableSpace α] (μ : Measure α)
    (A : Set (α → ℝ)) : kyFanHausdorffEDist μ A A = 0 := by
  refine nonpos_iff_eq_zero.mp (max_le ?_ ?_) <;>
    exact iSup₂_le fun f hf ↦ (iInf₂_le f hf).trans_eq (kyFanEDist_self μ f)

/-- Symmetry of `MeasureTheory.kyFanHausdorffEDist`. -/
theorem kyFanHausdorffEDist_comm {α : Type*} [MeasurableSpace α] (μ : Measure α)
    (A B : Set (α → ℝ)) : kyFanHausdorffEDist μ A B = kyFanHausdorffEDist μ B A := by
  simp only [kyFanHausdorffEDist, kyFanEDist_comm, max_comm]

/-- Upper bound criterion for `MeasureTheory.kyFanHausdorffEDist`. -/
theorem kyFanHausdorffEDist_le {α : Type*} [MeasurableSpace α] {μ : Measure α}
    {A B : Set (α → ℝ)} {c : ℝ≥0∞} (hAB : ∀ f ∈ A, ∃ g ∈ B, kyFanEDist μ f g ≤ c)
    (hBA : ∀ g ∈ B, ∃ f ∈ A, kyFanEDist μ f g ≤ c) : kyFanHausdorffEDist μ A B ≤ c :=
  max_le (iSup₂_le fun f hf ↦ let ⟨g, hg, hle⟩ := hAB f hf; (iInf₂_le g hg).trans hle)
    (iSup₂_le fun g hg ↦ let ⟨f, hf, hle⟩ := hBA g hg; (iInf₂_le f hf).trans hle)

variable {X Y : Type*} [PseudoEMetricSpace X] [MeasurableSpace X]
  [PseudoEMetricSpace Y] [MeasurableSpace Y]

/-- Gromov's observable extended distance $d_{\mathrm{conc}}(\mu, \nu) \in [0, \infty]$. -/
def obsEDist (μ : Measure X) (ν : Measure Y) : ℝ≥0∞ :=
  ⨅ (φ : I → X) (ψ : I → Y) (_ : MeasurePreserving φ volume μ) (_ : MeasurePreserving ψ volume ν),
    kyFanHausdorffEDist volume ((· ∘ φ) '' {f : X → ℝ | LipschitzWith 1 f})
      ((· ∘ ψ) '' {g : Y → ℝ | LipschitzWith 1 g})

/-- Definitional unfolding of `MeasureTheory.obsEDist`. -/
theorem obsEDist_def (μ : Measure X) (ν : Measure Y) :
    obsEDist μ ν =
      ⨅ (φ : I → X) (ψ : I → Y) (_ : MeasurePreserving φ volume μ)
        (_ : MeasurePreserving ψ volume ν),
        kyFanHausdorffEDist volume ((· ∘ φ) '' {f : X → ℝ | LipschitzWith 1 f})
          ((· ∘ ψ) '' {g : Y → ℝ | LipschitzWith 1 g}) := rfl

/-- Upper bound witness introduction for `MeasureTheory.obsEDist`. -/
theorem obsEDist_le {μ : Measure X} {ν : Measure Y} {φ : I → X} {ψ : I → Y}
    (hφ : MeasurePreserving φ volume μ) (hψ : MeasurePreserving ψ volume ν) :
    obsEDist μ ν ≤ kyFanHausdorffEDist volume ((· ∘ φ) '' {f : X → ℝ | LipschitzWith 1 f})
      ((· ∘ ψ) '' {g : Y → ℝ | LipschitzWith 1 g}) :=
  iInf_le_of_le φ <| iInf_le_of_le ψ <| iInf_le_of_le hφ <| iInf_le _ hψ

/-- Symmetry of `MeasureTheory.obsEDist`. -/
theorem obsEDist_comm (μ : Measure X) (ν : Measure Y) : obsEDist μ ν = obsEDist ν μ := by
  refine le_antisymm ?_ ?_ <;>
    exact le_iInf fun _ ↦ le_iInf fun _ ↦ le_iInf fun hψ ↦ le_iInf fun hφ ↦ by
      rw [kyFanHausdorffEDist_comm]; exact obsEDist_le hφ hψ

/-- Every standard Borel probability measure is at observable distance `0` from itself. -/
@[simp] theorem obsEDist_self [StandardBorelSpace X] (μ : Measure X) [IsProbabilityMeasure μ] :
    obsEDist μ μ = 0 :=
  let ⟨_, hφ⟩ := Measure.exists_measurePreserving_from_unitInterval μ
  nonpos_iff_eq_zero.mp ((obsEDist_le hφ hφ).trans_eq (kyFanHausdorffEDist_self _ _))

/-- Between any two standard Borel probability measures, `obsEDist μ ν ≤ 1`. -/
theorem obsEDist_le_one [StandardBorelSpace X] [StandardBorelSpace Y]
    (μ : Measure X) [IsProbabilityMeasure μ] (ν : Measure Y) [IsProbabilityMeasure ν] :
    obsEDist μ ν ≤ 1 := by
  obtain ⟨_, hφ⟩ := Measure.exists_measurePreserving_from_unitInterval μ
  obtain ⟨_, hψ⟩ := Measure.exists_measurePreserving_from_unitInterval ν
  refine (obsEDist_le hφ hψ).trans (kyFanHausdorffEDist_le ?_ ?_) <;>
    rintro _ ⟨_, -, rfl⟩ <;> exact ⟨(fun _ ↦ 0) ∘ _,
      ⟨fun _ ↦ 0, (LipschitzWith.const 0).weaken zero_le_one, rfl⟩,
      (kyFanEDist_le_measure_univ volume _ _).trans_eq measure_univ⟩

/-- **Upper bound of observable distance to a point**. -/
theorem obsEDist_dirac_unit_le_obsDiamTotal [OpensMeasurableSpace X] [StandardBorelSpace X]
    (μ : Measure X) [IsProbabilityMeasure μ] : obsEDist μ (Measure.dirac ()) ≤ obsDiamTotal μ := by
  obtain ⟨φ, hφ⟩ := Measure.exists_measurePreserving_from_unitInterval μ
  have hψ : MeasurePreserving (fun _ : I ↦ ()) volume (Measure.dirac ()) :=
    ⟨measurable_const, by rw [Measure.map_const, measure_univ, one_smul]⟩
  refine le_iInf fun κ ↦ le_iInf fun _ ↦ ENNReal.le_of_forall_pos_le_add fun ε hε hlt ↦
    (obsEDist_le hφ hψ).trans (kyFanHausdorffEDist_le ?_ fun _ ⟨g, _, hg⟩ ↦ hg ▸
      ⟨(fun _ ↦ g ()) ∘ φ, ⟨fun _ ↦ g (), (LipschitzWith.const (g ())).weaken zero_le_one, rfl⟩,
        (kyFanEDist_self volume (fun _ ↦ g ())).trans_le bot_le⟩)
  rintro _ ⟨f, hf, rfl⟩
  have hpd_lt : partialDiam (μ.map f) (1 - κ) < max κ (obsDiam μ κ) + ε :=
    (partialDiam_map_le_obsDiam hf).trans_lt <| (le_max_right κ (obsDiam μ κ)).trans_lt
      (ENNReal.lt_add_right hlt.ne (by exact_mod_cast hε.ne'))
  obtain ⟨A, hA, hμA, hdiamA⟩ := by simpa only [partialDiam, iInf_lt_iff] using hpd_lt
  rcases A.eq_empty_or_nonempty with rfl | ⟨c, hcA⟩
  · rw [measure_empty, nonpos_iff_eq_zero, tsub_eq_zero_iff_le] at hμA
    exact ⟨(fun _ ↦ 0) ∘ (fun _ : I ↦ ()),
      ⟨fun _ ↦ 0, (LipschitzWith.const 0).weaken zero_le_one, rfl⟩,
      ((kyFanEDist_le_measure_univ volume _ _).trans_eq measure_univ).trans
        (hμA.trans ((le_max_left _ _).trans le_self_add))⟩
  · refine ⟨(fun _ ↦ c) ∘ (fun _ : I ↦ ()),
      ⟨fun _ ↦ c, (LipschitzWith.const c).weaken zero_le_one, rfl⟩, kyFanEDist_le_iff.mpr ?_⟩
    have hfm : Measurable f := hf.continuous.measurable
    exact (measure_mono (t := (f ∘ φ) ⁻¹' Aᶜ) fun s hs hmem ↦
        (not_le.mpr hs) ((Metric.edist_le_ediam_of_mem hmem hcA).trans hdiamA.le)).trans <|
      (prob_compl_eq_one_sub ((hfm.comp hφ.measurable) hA)).trans_le <| by
        rw [preimage_comp, hφ.measure_preimage (hfm hA).nullMeasurableSet,
          ← Measure.map_apply hfm hA]
        exact (tsub_le_iff_left.mpr (tsub_le_iff_right.mp hμA)).trans
          ((le_max_left _ _).trans le_self_add)

/-- **Lower bound of observable distance to a point**. -/
theorem obsDiamTotal_le_two_mul_obsEDist_dirac_unit [OpensMeasurableSpace X] (μ : Measure X) :
    obsDiamTotal μ ≤ 2 * obsEDist μ (Measure.dirac ()) := by
  refine ENNReal.le_of_forall_pos_le_add fun ε hε hlt ↦ ?_
  have hfin : obsEDist μ (Measure.dirac ()) ≠ ∞ := fun htop ↦ by
    rw [htop, ENNReal.mul_top two_ne_zero] at hlt; exact lt_irrefl _ hlt
  have hε2 : (0 : ℝ≥0∞) < (ε : ℝ≥0∞) / 2 :=
    ENNReal.div_pos (by exact_mod_cast hε.ne') ENNReal.ofNat_ne_top
  set η := obsEDist μ (Measure.dirac ()) + (ε : ℝ≥0∞) / 2
  obtain ⟨φ, ψ, hφ, -, hH⟩ := by
    simpa only [obsEDist, iInf_lt_iff] using ENNReal.lt_add_right hfin hε2.ne'
  have hobs : obsDiam μ η ≤ 2 * η := obsDiam_le fun f hf ↦ by
    have hf_lt : (⨅ g ∈ (· ∘ ψ) '' {g : Unit → ℝ | LipschitzWith 1 g},
        kyFanEDist volume (f ∘ φ) g) < η :=
      (le_iSup₂ (f := fun u (_ : u ∈ (· ∘ φ) '' {h : X → ℝ | LipschitzWith 1 h}) ↦
        ⨅ v ∈ (· ∘ ψ) '' {g : Unit → ℝ | LipschitzWith 1 g}, kyFanEDist volume u v)
        (f ∘ φ) ⟨f, hf, rfl⟩).trans_lt ((le_max_left _ _).trans_lt hH)
    obtain ⟨_, ⟨g, -, rfl⟩, hkf⟩ := by simpa only [iInf_lt_iff, exists_prop] using hf_lt
    change kyFanEDist volume (f ∘ φ) (g ∘ ψ) < η at hkf
    rw [show (g ∘ ψ) = fun _ : I ↦ g () from funext fun _ ↦ congrArg g (Subsingleton.elim _ _)]
      at hkf
    have hball : MeasurableSet (Metric.closedEBall (g ()) η) :=
      Metric.isClosed_closedEBall.measurableSet
    have hfm : Measurable f := hf.continuous.measurable
    refine (partialDiam_le hball ?_).trans Metric.ediam_closedEBall_le
    rw [Measure.map_apply hfm hball, ← hφ.measure_preimage (hfm hball).nullMeasurableSet,
      tsub_le_iff_right]
    have hadd := measure_add_measure_compl (μ := volume) (hφ.measurable (hfm hball))
    rw [measure_univ, show (φ ⁻¹' (f ⁻¹' Metric.closedEBall (g ()) η))ᶜ =
      {s : I | η < edist (f (φ s)) (g ())} by ext s; simp [not_le]] at hadd
    exact hadd.symm.trans_le (add_le_add le_rfl (kyFanEDist_le_iff.mp hkf.le))
  exact (obsDiamTotal_le (hε2.trans_le le_add_self)).trans <| (max_le_max le_rfl hobs).trans_eq <|
    by rw [max_eq_right (by rw [two_mul]; exact le_self_add), mul_add,
        ENNReal.mul_div_cancel two_ne_zero ENNReal.ofNat_ne_top]
end ObsEDist

section ObsEDistMetric

/-- A measure-preserving isometry puts its source and target at observable distance `0`. -/
theorem obsEDist_eq_zero_of_measurePreserving_isometry {X Y : Type*}
    [PseudoMetricSpace X] [MeasurableSpace X] [StandardBorelSpace X]
    [PseudoMetricSpace Y] [MeasurableSpace Y]
    {μ : Measure X} [IsProbabilityMeasure μ] {ν : Measure Y} {T : X → Y}
    (hT_iso : Isometry T) (hT_mp : MeasurePreserving T μ ν) : obsEDist μ ν = 0 := by
  obtain ⟨φ, hφ⟩ := Measure.exists_measurePreserving_from_unitInterval μ
  refine nonpos_iff_eq_zero.mp <| (obsEDist_le hφ (hT_mp.comp hφ)).trans (kyFanHausdorffEDist_le ?_
    fun _ ⟨g, hg, h⟩ ↦ h ▸ ⟨(g ∘ T) ∘ φ,
      ⟨g ∘ T, by simpa using hg.comp hT_iso.lipschitzWith, rfl⟩, (kyFanEDist_self volume _).le⟩)
  rintro _ ⟨f, hf, rfl⟩; classical
  let h0 : Y → ℝ := fun y ↦ if h : y ∈ range T then f h.choose else 0
  have hh0_lip : LipschitzOnWith 1 h0 (range T) :=
    LipschitzOnWith.of_dist_le_mul fun y₁ hy₁ y₂ hy₂ ↦ by
      simp only [h0, hy₁, hy₂, ↓reduceDIte, NNReal.coe_one, one_mul]
      exact (show dist (f hy₁.choose) (f hy₂.choose) ≤ dist hy₁.choose hy₂.choose by
        simpa using hf.dist_le_mul hy₁.choose hy₂.choose).trans_eq
        (by rw [← hT_iso.dist_eq, hy₁.choose_spec, hy₂.choose_spec])
  obtain ⟨g, hg_lip, hg_eq⟩ := hh0_lip.extend_real
  refine ⟨g ∘ (T ∘ φ), ⟨g, hg_lip, rfl⟩, ?_⟩
  rw [show g ∘ (T ∘ φ) = f ∘ φ from funext fun s ↦ by
    have hmem : T (φ s) ∈ range T := ⟨φ s, rfl⟩
    simp only [Function.comp_apply, ← hg_eq hmem, h0, hmem, ↓reduceDIte]
    have hd0 : dist hmem.choose (φ s) = 0 := by rw [← hT_iso.dist_eq, hmem.choose_spec, dist_self]
    exact dist_eq_zero.mp (le_antisymm
      (by simpa [hd0] using hf.dist_le_mul hmem.choose (φ s)) dist_nonneg), kyFanEDist_self]

/-- One-sided McShane infimal approximation along a box-distance witness. -/
private lemma exists_lipschitz_kyFanEDist_le_of_box {X Y : Type*} [PseudoMetricSpace X]
    [PseudoMetricSpace Y] {ε : ℝ≥0∞} (hεtop : ε ≠ ∞) {φ : I → X} {ψ : I → Y}
    {I₀ : Set I} (hI₀ : MeasurableSet I₀) (hvol : 1 - ε ≤ volume I₀)
    (hdist : ∀ s ∈ I₀, ∀ t ∈ I₀, edist (φ s) (φ t) - edist (ψ s) (ψ t) ≤ ε)
    {f : X → ℝ} (hf : LipschitzWith 1 f) :
    ∃ g : Y → ℝ, LipschitzWith 1 g ∧ kyFanEDist volume (f ∘ φ) (g ∘ ψ) ≤ ε := by
  rcases I₀.eq_empty_or_nonempty with rfl | ⟨s₀, hs₀⟩
  · rw [measure_empty, nonpos_iff_eq_zero, tsub_eq_zero_iff_le] at hvol
    exact ⟨fun _ ↦ 0, (LipschitzWith.const 0).weaken zero_le_one,
      (kyFanEDist_le_measure_univ volume _ _).trans (measure_univ.trans_le hvol)⟩
  have hd_real : ∀ s ∈ I₀, ∀ t ∈ I₀, dist (φ s) (φ t) ≤ dist (ψ s) (ψ t) + ε.toReal :=
    fun s hs t ht ↦ by
      have h1' : ENNReal.ofReal (dist (φ s) (φ t)) ≤
          ENNReal.ofReal (ε.toReal + dist (ψ s) (ψ t)) := by
        rw [ENNReal.ofReal_add ENNReal.toReal_nonneg dist_nonneg, ENNReal.ofReal_toReal hεtop,
          ← edist_dist, ← edist_dist]; exact tsub_le_iff_right.mp (hdist s hs t ht)
      linarith [(ENNReal.ofReal_le_ofReal_iff (by positivity)).mp h1']
  have hf_sub : ∀ s t : I, f (φ s) - f (φ t) ≤ dist (φ s) (φ t) := fun s t ↦
    (le_abs_self _).trans <| by simpa [Real.dist_eq] using hf.dist_le_mul (φ s) (φ t)
  let g : Y → ℝ := fun y ↦ ⨅ s : I₀, (f (φ s.val) + dist y (ψ s.val))
  have hbdd : ∀ y : Y, BddBelow (range fun s : I₀ ↦ f (φ s.val) + dist y (ψ s.val)) := fun y ↦
    ⟨f (φ s₀) - ε.toReal - dist y (ψ s₀), by
      rintro _ ⟨⟨s, hs⟩, rfl⟩
      have htri := dist_triangle (ψ s₀) y (ψ s); rw [dist_comm (ψ s₀) y] at htri
      linarith [hd_real s₀ hs₀ s hs, hf_sub s₀ s]⟩
  have : Nonempty I₀ := ⟨⟨s₀, hs₀⟩⟩
  have hg_lip : LipschitzWith 1 g := LipschitzWith.of_dist_le_mul fun y₁ y₂ ↦ by
    rw [NNReal.coe_one, one_mul, Real.dist_eq, abs_le]
    have hsub : ∀ a b : Y, g a ≤ g b + dist a b := fun a b ↦ by
      have : g a - dist a b ≤ g b := le_ciInf fun s ↦ by
        linarith [ciInf_le (hbdd a) s, dist_triangle a b (ψ s.val)]
      linarith
    exact ⟨by linarith [hsub y₂ y₁, dist_comm y₂ y₁], by linarith [hsub y₁ y₂]⟩
  refine ⟨g, hg_lip, kyFanEDist_le_iff.mpr <| (measure_mono (t := I₀ᶜ) fun s hs hsI₀ ↦ ?_).trans <|
    (prob_compl_eq_one_sub hI₀).trans_le (tsub_le_iff_left.mpr (tsub_le_iff_right.mp hvol))⟩
  have hupper : g (ψ s) ≤ f (φ s) := by
    simpa only [dist_self, add_zero] using ciInf_le (hbdd (ψ s)) ⟨s, hsI₀⟩
  have hlower : f (φ s) - ε.toReal ≤ g (ψ s) :=
    le_ciInf fun t ↦ by linarith [hd_real s hsI₀ t.val t.property, hf_sub s t.val]
  exact (not_le.mpr (show ε < edist (f (φ s)) (g (ψ s)) from hs)) <| by
    rw [edist_dist, Real.dist_eq, ← ENNReal.ofReal_toReal hεtop]
    exact ENNReal.ofReal_le_ofReal (abs_sub_le_iff.mpr ⟨by linarith, by linarith⟩)

/-- **Observable distance is bounded by box distance**. -/
theorem obsEDist_le_boxEDist {X Y : Type*} [PseudoMetricSpace X] [MeasurableSpace X]
    [PseudoMetricSpace Y] [MeasurableSpace Y] (μ : Measure X) (ν : Measure Y) :
    obsEDist μ ν ≤ boxEDist μ ν :=
  le_iInf fun ε ↦ le_iInf fun _ ↦ le_iInf fun _ ↦ le_iInf fun hφ ↦ le_iInf fun hψ ↦
    le_iInf fun _ ↦ le_iInf fun hI₀ ↦ le_iInf fun hvol ↦ le_iInf fun hdist ↦
      (eq_or_ne ε ∞).elim (fun h ↦ h ▸ le_top) fun hεtop ↦
        (obsEDist_le hφ hψ).trans <| kyFanHausdorffEDist_le
          (fun _ ⟨f, hf, hEq⟩ ↦ hEq ▸
            let ⟨g, hg, hkf⟩ := exists_lipschitz_kyFanEDist_le_of_box hεtop hI₀ hvol
              (fun s hs t ht ↦ (max_le_iff.mp (hdist s hs t ht)).1) hf
            ⟨g ∘ _, ⟨g, hg, rfl⟩, hkf⟩)
          (fun _ ⟨g, hg, hEq⟩ ↦ hEq ▸
            let ⟨f, hf, hkf⟩ := exists_lipschitz_kyFanEDist_le_of_box hεtop hI₀ hvol
              (fun s hs t ht ↦ (max_le_iff.mp (hdist s hs t ht)).2) hg
            ⟨f ∘ _, ⟨f, hf, rfl⟩, by rwa [kyFanEDist_comm]⟩)

/-- **Concentration to a one-point space characterizes Lévy families**. -/
theorem tendsto_obsEDist_dirac_unit_iff_isLevyFamily {X : ℕ → Type*} [∀ n, MetricSpace (X n)]
    [∀ n, MeasurableSpace (X n)] [∀ n, OpensMeasurableSpace (X n)] [∀ n, StandardBorelSpace (X n)]
    {μ : ∀ n, Measure (X n)} [∀ n, IsProbabilityMeasure (μ n)] :
    Tendsto (fun n ↦ obsEDist (μ n) (Measure.dirac ())) atTop (𝓝 0) ↔ IsLevyFamily μ :=
  ⟨fun h ↦ tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
      (by simpa only [mul_zero] using ENNReal.Tendsto.const_mul h (Or.inr ENNReal.ofNat_ne_top))
      (fun _ ↦ bot_le) fun n ↦ obsDiamTotal_le_two_mul_obsEDist_dirac_unit (μ n),
    fun h ↦ tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds h
      (fun _ ↦ bot_le) fun n ↦ obsEDist_dirac_unit_le_obsDiamTotal (μ n)⟩
end ObsEDistMetric

/-! ### 5. Non-Vacuity Witnesses on a Two-Point Metric Measure Space -/

section NonVacuityWitnesses

/-- The uniform probability measure $\frac{1}{2}(\delta_0 + \delta_1)$ on $\mathbb{R}$. -/
def twoPointUniformMeasure : Measure ℝ :=
  (2 : ℝ≥0∞)⁻¹ • Measure.dirac (0 : ℝ) + (2 : ℝ≥0∞)⁻¹ • Measure.dirac (1 : ℝ)

instance instIsProbabilityMeasureTwoPointUniformMeasure :
    IsProbabilityMeasure twoPointUniformMeasure where
  measure_univ := by simp [twoPointUniformMeasure, ENNReal.inv_two_add_inv_two]

/-- For every $\kappa < 1/2$, `obsDiam twoPointUniformMeasure κ = 1`. -/
theorem obsDiam_twoPointUniformMeasure_of_lt_half {κ : ℝ≥0∞} (hκ : κ < (2 : ℝ≥0∞)⁻¹) :
    obsDiam twoPointUniformMeasure κ = 1 := by
  refine le_antisymm (obsDiam_le fun f hf ↦ ?_) <|
    (le_iInf fun A ↦ le_iInf fun hA ↦ le_iInf fun hμA ↦ ?_).trans
      (partialDiam_map_le_obsDiam LipschitzWith.id)
  · have hA : MeasurableSet ({f 0, f 1} : Set ℝ) :=
      (measurableSet_singleton _).union (measurableSet_singleton _)
    refine (partialDiam_le hA <| by
      rw [Measure.map_apply hf.continuous.measurable hA]
      exact tsub_le_self.trans <| (by simp [twoPointUniformMeasure, ENNReal.inv_two_add_inv_two] :
        (1 : ℝ≥0∞) = twoPointUniformMeasure {0, 1}).trans_le <|
          measure_mono fun x hx ↦ by rcases hx with rfl | rfl <;> simp).trans
      (Metric.ediam_le fun x hx y hy ↦ ?_)
    have h01 : edist (f 0) (f 1) ≤ 1 :=
      (by simpa using hf.edist_le_mul 0 1 : edist (f 0) (f 1) ≤ edist (0 : ℝ) 1).trans_eq
        (by simp [edist_dist])
    rcases hx with rfl | rfl <;> rcases hy with rfl | rfl <;>
      first | exact (edist_self _).trans_le zero_le_one | exact h01 | rwa [edist_comm]
  · rw [Measure.map_id] at hμA
    have hhalf_lt : (2 : ℝ≥0∞)⁻¹ < 1 - κ := by
      by_contra hle; push Not at hle
      exact (not_le.mpr <| by
        rw [← ENNReal.inv_two_add_inv_two]; exact ENNReal.add_lt_add_left (by simp) hκ)
        (tsub_le_iff_right.mp hle)
    have h0 : (0 : ℝ) ∈ A := by
      by_contra h0; refine (not_le.mpr hhalf_lt) (hμA.trans ?_)
      by_cases h1 : (1 : ℝ) ∈ A <;> simp [twoPointUniformMeasure, Measure.dirac_apply' _ hA, h0, h1]
    have h1 : (1 : ℝ) ∈ A := by
      by_contra h1; refine (not_le.mpr hhalf_lt) (hμA.trans ?_)
      simp [twoPointUniformMeasure, Measure.dirac_apply' _ hA, h0, h1]
    exact (by simp [edist_dist] : (1 : ℝ≥0∞) = edist (0 : ℝ) 1).trans_le
      (Metric.edist_le_ediam_of_mem h0 h1)

/-- For every $\kappa \ge 1/2$, `obsDiam twoPointUniformMeasure κ = 0`. -/
theorem obsDiam_twoPointUniformMeasure_of_half_le {κ : ℝ≥0∞} (hκ : (2 : ℝ≥0∞)⁻¹ ≤ κ) :
    obsDiam twoPointUniformMeasure κ = 0 := nonpos_iff_eq_zero.mp <| obsDiam_le fun f hf ↦
  (partialDiam_le (measurableSet_singleton (f 0)) <| (tsub_le_iff_right.mpr <|
    ENNReal.inv_two_add_inv_two.symm.trans_le (add_le_add le_rfl hκ)).trans <| by
      rw [Measure.map_apply hf.continuous.measurable (measurableSet_singleton _)]
      exact (by simp [twoPointUniformMeasure] : (2 : ℝ≥0∞)⁻¹ ≤ twoPointUniformMeasure {0}).trans <|
        measure_mono fun x hx ↦ by simp only [mem_singleton_iff] at hx; simp [hx]).trans_eq
    Metric.ediam_singleton

/-- For $0 < \kappa \le 1/2$, `separationDist₂ twoPointUniformMeasure κ κ = 1`. -/
theorem separationDist₂_twoPointUniformMeasure_of_le_half {κ : ℝ≥0∞} (hκ0 : 0 < κ)
    (hκ : κ ≤ (2 : ℝ≥0∞)⁻¹) : separationDist₂ twoPointUniformMeasure κ κ = 1 := by
  refine le_antisymm (separationDist₂_le fun A₀ hA₀ hμ₀ A₁ hA₁ hμ₁ ↦ ?_) <|
    (by simp [edist_dist] : (1 : ℝ≥0∞) = setInfEdist ({(0 : ℝ)} : Set ℝ) {1}).trans_le <|
      setInfEdist_le_separationDist₂ (measurableSet_singleton _)
        (hκ.trans (by simp [twoPointUniformMeasure])) (measurableSet_singleton _)
        (hκ.trans (by simp [twoPointUniformMeasure]))
  have hmem : ∀ {A : Set ℝ}, MeasurableSet A → κ ≤ twoPointUniformMeasure A →
      (0 : ℝ) ∈ A ∨ (1 : ℝ) ∈ A := fun {A} hA hμA ↦ by
    by_contra h; push Not at h
    exact (not_le.mpr hκ0) (hμA.trans_eq (by simp [twoPointUniformMeasure,
      Measure.dirac_apply' _ hA, indicator_of_notMem h.1, indicator_of_notMem h.2]))
  rcases hmem hA₀ hμ₀ with h0 | h1 <;> rcases hmem hA₁ hμ₁ with h0' | h1' <;>
    first | exact (setInfEdist_le_edist h0 h0').trans (by simp)
          | exact (setInfEdist_le_edist h0 h1').trans (by simp [edist_dist])
          | exact (setInfEdist_le_edist h1 h0').trans (by simp [edist_dist])
          | exact (setInfEdist_le_edist h1 h1').trans (by simp)

/-- Positive witness for `IsLevyFamily`: constant Dirac measures on `ℝ` form a Lévy family. -/
theorem isLevyFamily_dirac_const :
    IsLevyFamily (X := fun _ : ℕ ↦ ℝ) (fun _ ↦ Measure.dirac (0 : ℝ)) :=
  isLevyFamily_iff_forall_obsDiam.mpr fun κ _ ↦ by
    have hzero : obsDiam (Measure.dirac (0 : ℝ)) κ = 0 := nonpos_iff_eq_zero.mp <|
      obsDiam_le fun f hf ↦ (partialDiam_le (measurableSet_singleton (f 0)) <| by
        rw [Measure.map_apply hf.continuous.measurable (measurableSet_singleton _)]; simp).trans_eq
        Metric.ediam_singleton
    simpa only [hzero] using tendsto_const_nhds

/-- Negative witness for `IsLevyFamily`: constant `twoPointUniformMeasure` is not a Lévy family. -/
theorem not_isLevyFamily_twoPointUniformMeasure :
    ¬ IsLevyFamily (X := fun _ : ℕ ↦ ℝ) (fun _ ↦ twoPointUniformMeasure) := fun h ↦ by
  have hlim := isLevyFamily_iff_forall_obsDiam.mp h (4 : ℝ≥0∞)⁻¹ (by simp)
  rw [obsDiam_twoPointUniformMeasure_of_lt_half (ENNReal.inv_lt_inv.mpr (by norm_num))] at hlim
  exact one_ne_zero (tendsto_nhds_unique tendsto_const_nhds hlim)
end NonVacuityWitnesses
end MeasureTheory
