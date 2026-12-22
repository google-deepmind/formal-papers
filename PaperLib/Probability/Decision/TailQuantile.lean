module

public import PaperLib.Probability.Decision.RiskMeasure
public import TauCeti.Probability.Martingale.MaximalInequality.Basic

import TauCeti.Probability.Martingale.Basic
import TauCeti.Probability.Quantile.Map

/-!
# Tail Quantiles, Entropic Quantiles, and Submartingale CVaR Inequalities

This module develops the upper-tail quantile function $Q_X(u) = F_X^{\leftarrow +}(1 - u)$,
the entropic quantile $Q^{\mathrm{ent}}_X(u) = \inf_{t > 0} t^{-1} \log(u^{-1} \mathbb{E}[e^{t X}])$
in `EReal` (guarded against Bochner's default $\int = 0$ on non-integrable exponentials), Rio's
(2017) submartingale $\mathrm{CVaR}$ maximal inequality, and sharp finite witnesses:

1. **Tail quantile (`ProbabilityTheory.tailQuantile`)**: upper quantile at the complementary level
   $1 - u$, its infimum characterization $\inf \{t : \mathbb{P}(t < X) < u\}$, Galois equivalence,
   antitonicity on $(0, 1)$, tail probability bounds, almost-everywhere monotonicity,
   cash-translation equivariance, Acerbi–Tasche integral representation of Expected Shortfall
   (`ProbabilityTheory.rvExpectedShortfall_eq_setIntegral_tailQuantile`), and the quantile lower
   bound `ProbabilityTheory.tailQuantile_le_rvExpectedShortfall`.
2. **Entropic quantile (`ProbabilityTheory.entropicQuantile`, `entropicQuantileReal`)**:
   Chernoff and Rockafellar–Uryasev domination bounds
   (`ProbabilityTheory.tailQuantile_le_entropicQuantile`,
   `ProbabilityTheory.rvExpectedShortfall_le_entropicQuantile`), monotonicity, cash-translation
   equivariance, positive homogeneity, subadditivity via Hölder's inequality at
   $t = t_1 t_2 / (t_1 + t_2)$ (`ProbabilityTheory.entropicQuantile_add_le`), tail-probability
   control (`ProbabilityTheory.measureReal_gt_entropicQuantile_le`), and finiteness when a positive
   exponential moment exists (`ProbabilityTheory.entropicQuantile_eq_coe_entropicQuantileReal`).
3. **Submartingale CVaR maximal inequality (Rio 2017, Lemma 2.3)**: for any nonnegative
   discrete-time submartingale $S$,
   `MeasureTheory.Submartingale.tailQuantile_partialSups_le_rvExpectedShortfall` bounds
   $Q_{\max_{k \le n} S_k}(u) \le \mathrm{ES}_{1 - u}(S_n)$, and
   `MeasureTheory.Submartingale.tailQuantile_finsetMax_le_rvExpectedShortfall` covers
   $\max_{1 \le k \le n} S_k$ across all $n \in \mathbb{N}$.
4. **Sharp witnesses**: a fair-coin `Bool` atom-gap witness separating Expected Shortfall from the
   naive tail conditional expectation $\mathbb{E}[X \mid X \ge Q_X(u)]$, a `Fin 3` witness for
   non-subadditivity of `tailQuantile`, and a symmetric `Bool` martingale witness for the
   submartingale maximal $\mathrm{CVaR}$ and entropic quantile bounds.

## Main declarations

* `ProbabilityTheory.tailQuantile`, `ProbabilityTheory.tailQuantile_eq_sInf_lt`,
  `ProbabilityTheory.le_tailQuantile_iff`, `ProbabilityTheory.antitoneOn_tailQuantile`,
  `ProbabilityTheory.measureReal_gt_tailQuantile_le`,
  `ProbabilityTheory.measureReal_le_tailQuantile_ge`,
  `ProbabilityTheory.tailQuantile_mono_ae`, `ProbabilityTheory.tailQuantile_add_const`,
  `ProbabilityTheory.rvExpectedShortfall_eq_setIntegral_tailQuantile`,
  `ProbabilityTheory.tailQuantile_le_rvExpectedShortfall`.
* `ProbabilityTheory.entropicQuantile`, `ProbabilityTheory.entropicQuantileReal`,
  `ProbabilityTheory.entropicQuantile_le_of_integrable`,
  `ProbabilityTheory.rvExpectedShortfall_le_entropicQuantile`,
  `ProbabilityTheory.tailQuantile_le_entropicQuantile`,
  `ProbabilityTheory.entropicQuantile_add_le`,
  `ProbabilityTheory.measureReal_gt_entropicQuantile_le`,
  `ProbabilityTheory.entropicQuantile_eq_coe_entropicQuantileReal`.
* `MeasureTheory.Submartingale.tailQuantile_partialSups_le_rvExpectedShortfall`,
  `MeasureTheory.Submartingale.tailQuantile_finsetMax_le_rvExpectedShortfall`.
* `ProbabilityTheory.exists_rvExpectedShortfall_ne_tailConditionalExpectation_bool`,
  `ProbabilityTheory.tailQuantile_add_gt_uniformOn_fin3`,
  `ProbabilityTheory.exists_symmetric_bool_martingale_tailQuantile_cvar_entropic`.

## References

* Mattes Mollenhauer, Christian Fiedler, *Fuk-Nagaev inequality in smooth Banach spaces: Optimum
  bounds for distributions of heavy-tailed martingales*, arXiv:2512.10012 (2025) (source
  licensed under CC BY 4.0).
-/

public section

open Filter MeasureTheory Set
open scoped ENNReal NNReal unitInterval

namespace ProbabilityTheory

/-! ### Tail quantile and Expected Shortfall representation -/

section TailQuantile

variable {Ω : Type*} [MeasurableSpace Ω]

/-- **Upper-tail quantile** $Q_X(u)$ of a real random variable `X` under `P` at tail level `u`:
the upper quantile of the law `P.map X` at the complementary cumulative level `1 - u`. -/
noncomputable def tailQuantile (P : Measure Ω) (u : ℝ) (X : Ω → ℝ) : ℝ :=
  (P.map X).upperQuantile (1 - u)

/-- Definitional equality for `ProbabilityTheory.tailQuantile`. -/
lemma tailQuantile_def (P : Measure Ω) (u : ℝ) :
    tailQuantile P u = fun X ↦ (P.map X).upperQuantile (1 - u) := by rfl

/-- Pointwise evaluation of `ProbabilityTheory.tailQuantile`. -/
@[simp, grind =] lemma tailQuantile_apply (P : Measure Ω) (u : ℝ) (X : Ω → ℝ) :
    tailQuantile P u X = (P.map X).upperQuantile (1 - u) := by rfl

/-- `tailQuantile` is invariant under `P`-almost-everywhere equality. -/
theorem tailQuantile_congr_ae {P : Measure Ω} {u : ℝ} {X Y : Ω → ℝ} (hXY : X =ᵐ[P] Y) :
    tailQuantile P u X = tailQuantile P u Y := by
  rw [tailQuantile_apply, tailQuantile_apply, Measure.map_congr hXY]

/-- **Infimum tail characterization of `tailQuantile`**: on a probability space, for any
`AEMeasurable` random variable `X` and any `u : ℝ`,
`tailQuantile P u X = sInf {t : ℝ | P.real {ω | t < X ω} < u}`. -/
theorem tailQuantile_eq_sInf_lt {P : Measure Ω} [IsProbabilityMeasure P] (u : ℝ) {X : Ω → ℝ}
    (hX : AEMeasurable X P) :
    tailQuantile P u X = sInf {t : ℝ | P.real {ω | t < X ω} < u} := by
  rw [tailQuantile_apply, Measure.upperQuantile_def]
  congr 1
  ext t
  simp only [mem_ofPred_eq]
  have hcompl : {ω | t < X ω} = (X ⁻¹' Iic t)ᶜ := by
    ext ω
    simp [not_le]
  have hnull : NullMeasurableSet (X ⁻¹' Iic t) P := hX.nullMeasurable measurableSet_Iic
  rw [hcompl, probReal_compl_eq_one_sub₀ hnull, Measure.cdf_map P X hX t]
  constructor <;> intro h <;> linarith

/-- **Galois lower-bound characterization of `tailQuantile`**: for `u ∈ Set.Ioo 0 1` and
`AEMeasurable X P`, `t ≤ tailQuantile P u X ↔ u ≤ P.real {ω | t ≤ X ω}`. -/
theorem le_tailQuantile_iff {P : Measure Ω} [IsProbabilityMeasure P] {u : ℝ}
    (hu : u ∈ Set.Ioo (0 : ℝ) 1) {X : Ω → ℝ} (hX : AEMeasurable X P) {t : ℝ} :
    t ≤ tailQuantile P u X ↔ u ≤ P.real {ω | t ≤ X ω} := by
  have hprob : IsProbabilityMeasure (P.map X) :=
    (Measure.isProbabilityMeasure_map_iff hX).mpr ‹_›
  have hcompl : {ω | t ≤ X ω} = (X ⁻¹' Iio t)ᶜ := by
    ext ω
    simp [not_lt]
  have hnull : NullMeasurableSet (X ⁻¹' Iio t) P := hX.nullMeasurable measurableSet_Iio
  rw [tailQuantile_apply, Measure.le_upperQuantile_iff (P.map X) (sub_pos.mpr hu.2)
    (by linarith [hu.1]), map_measureReal_apply_of_aemeasurable hX measurableSet_Iio,
    hcompl, probReal_compl_eq_one_sub₀ hnull]
  constructor <;> intro h <;> linarith

/-- **Dual strict-upper-bound characterization of `tailQuantile`**: for `u ∈ Set.Ioo 0 1` and
`AEMeasurable X P`, `tailQuantile P u X < t ↔ P.real {ω | t ≤ X ω} < u`. -/
theorem tailQuantile_lt_iff {P : Measure Ω} [IsProbabilityMeasure P] {u : ℝ}
    (hu : u ∈ Set.Ioo (0 : ℝ) 1) {X : Ω → ℝ} (hX : AEMeasurable X P) {t : ℝ} :
    tailQuantile P u X < t ↔ P.real {ω | t ≤ X ω} < u := by
  simpa only [not_le] using (le_tailQuantile_iff hu hX (t := t)).not

/-- Sufficient two-sided probability sandwich determining `tailQuantile P u X = v`. -/
theorem tailQuantile_eq_of_le_measureReal_of_gt_lt {P : Measure Ω} [IsProbabilityMeasure P]
    {u : ℝ} (hu : u ∈ Set.Ioo (0 : ℝ) 1) {X : Ω → ℝ} (hX : AEMeasurable X P) {v : ℝ}
    (hle : u ≤ P.real {ω | v ≤ X ω}) (hlt : P.real {ω | v < X ω} < u) :
    tailQuantile P u X = v := by
  refine le_antisymm ?_ ((le_tailQuantile_iff hu hX).mpr hle)
  have hprob : IsProbabilityMeasure (P.map X) :=
    (Measure.isProbabilityMeasure_map_iff hX).mpr ‹_›
  have hcompl : {ω | v < X ω} = (X ⁻¹' Iic v)ᶜ := by
    ext ω
    simp [not_le]
  have hnull : NullMeasurableSet (X ⁻¹' Iic v) P := hX.nullMeasurable measurableSet_Iic
  rw [hcompl, probReal_compl_eq_one_sub₀ hnull, ← Measure.cdf_map P X hX v] at hlt
  rw [tailQuantile_apply]
  exact Measure.upperQuantile_le_of_lt_cdf (P.map X) (sub_pos.mpr hu.2) (by linarith)

/-- `u ↦ tailQuantile P u X` is antitone on `Set.Ioo 0 1`. -/
theorem antitoneOn_tailQuantile (P : Measure Ω) (X : Ω → ℝ) :
    AntitoneOn (fun u ↦ tailQuantile P u X) (Set.Ioo (0 : ℝ) 1) := by
  intro u₁ hu₁ u₂ hu₂ hle
  dsimp only
  rw [tailQuantile_apply, tailQuantile_apply]
  exact Measure.monotoneOn_upperQuantile (P.map X)
    ⟨sub_pos.mpr hu₂.2, by linarith [hu₂.1]⟩ ⟨sub_pos.mpr hu₁.2, by linarith [hu₁.1]⟩
    (sub_le_sub_left hle 1)

/-- For `u ∈ Set.Ioo 0 1` and `AEMeasurable X P`, the strict exceedance probability above
`tailQuantile P u X` is at most `u`. -/
theorem measureReal_gt_tailQuantile_le {P : Measure Ω} [IsProbabilityMeasure P] {u : ℝ}
    (hu : u ∈ Set.Ioo (0 : ℝ) 1) {X : Ω → ℝ} (hX : AEMeasurable X P) :
    P.real {ω | tailQuantile P u X < X ω} ≤ u := by
  have hprob : IsProbabilityMeasure (P.map X) :=
    (Measure.isProbabilityMeasure_map_iff hX).mpr ‹_›
  have hcdf := Measure.le_cdf_upperQuantile (P.map X) (by linarith [hu.1] : 1 - u < 1)
  have hcompl : {ω | tailQuantile P u X < X ω} = (X ⁻¹' Iic (tailQuantile P u X))ᶜ := by
    ext ω
    simp [not_le]
  have hnull : NullMeasurableSet (X ⁻¹' Iic (tailQuantile P u X)) P :=
    hX.nullMeasurable measurableSet_Iic
  rw [Measure.cdf_map P X hX _, ← tailQuantile_apply] at hcdf
  rw [hcompl, probReal_compl_eq_one_sub₀ hnull]
  linarith

/-- For `u ∈ Set.Ioo 0 1` and `AEMeasurable X P`, at least mass `1 - u` lies at or below
`tailQuantile P u X`. -/
theorem measureReal_le_tailQuantile_ge {P : Measure Ω} [IsProbabilityMeasure P] {u : ℝ}
    (hu : u ∈ Set.Ioo (0 : ℝ) 1) {X : Ω → ℝ} (hX : AEMeasurable X P) :
    1 - u ≤ P.real {ω | X ω ≤ tailQuantile P u X} := by
  have hprob : IsProbabilityMeasure (P.map X) :=
    (Measure.isProbabilityMeasure_map_iff hX).mpr ‹_›
  have hcdf := Measure.le_cdf_upperQuantile (P.map X) (by linarith [hu.1] : 1 - u < 1)
  rw [Measure.cdf_map P X hX _, ← tailQuantile_apply] at hcdf
  exact hcdf

/-- **Almost-everywhere monotonicity of `tailQuantile`** on `Set.Ioo 0 1`. -/
theorem tailQuantile_mono_ae {P : Measure Ω} [IsProbabilityMeasure P] {u : ℝ}
    (hu : u ∈ Set.Ioo (0 : ℝ) 1) {X Y : Ω → ℝ} (hX : AEMeasurable X P) (hY : AEMeasurable Y P)
    (hXY : X ≤ᵐ[P] Y) : tailQuantile P u X ≤ tailQuantile P u Y := by
  have hux : u ≤ P.real {ω | tailQuantile P u X ≤ X ω} := (le_tailQuantile_iff hu hX).mp le_rfl
  have huy : P.real {ω | tailQuantile P u X ≤ X ω} ≤ P.real {ω | tailQuantile P u X ≤ Y ω} :=
    ENNReal.toReal_mono (measure_ne_top P _)
      (measure_mono_ae (hXY.mono fun _ hω hle ↦ hle.trans hω))
  exact (le_tailQuantile_iff hu hY).mpr (hux.trans huy)

/-- **Cash-translation equivariance of `tailQuantile`** on `Set.Ioo 0 1`. -/
theorem tailQuantile_add_const {P : Measure Ω} [IsProbabilityMeasure P] {u : ℝ}
    (hu : u ∈ Set.Ioo (0 : ℝ) 1) {X : Ω → ℝ} (hX : AEMeasurable X P) (c : ℝ) :
    tailQuantile P u (fun ω ↦ X ω + c) = tailQuantile P u X + c := by
  have hprob : IsProbabilityMeasure (P.map X) :=
    (Measure.isProbabilityMeasure_map_iff hX).mpr ‹_›
  rw [tailQuantile_apply, tailQuantile_apply,
    show (fun ω ↦ X ω + c) = (fun x ↦ x + c) ∘ X from rfl,
    ← AEMeasurable.map_map_of_aemeasurable (measurable_add_const c).aemeasurable hX]
  exact Measure.upperQuantile_map_of_monotone (fun _ _ h ↦ add_le_add_left h c)
    (continuous_id.add continuous_const) (sub_pos.mpr hu.2) (by linarith [hu.1])

/-- Tail quantile of `0` vanishes on `Set.Ioo 0 1`. -/
theorem tailQuantile_zero (P : Measure Ω) [IsProbabilityMeasure P] {u : ℝ}
    (hu : u ∈ Set.Ioo (0 : ℝ) 1) : tailQuantile P u 0 = 0 := by
  refine tailQuantile_eq_of_le_measureReal_of_gt_lt hu aemeasurable_const ?_ ?_
  · have h1 : ({ω : Ω | (0 : ℝ) ≤ (0 : ℝ)} : Set Ω) = Set.univ := by ext; simp
    change u ≤ P.real {ω : Ω | (0 : ℝ) ≤ (0 : ℝ)}
    rw [h1, probReal_univ]; exact hu.2.le
  · have h2 : ({ω : Ω | (0 : ℝ) < (0 : ℝ)} : Set Ω) = ∅ := by ext; simp
    change P.real {ω : Ω | (0 : ℝ) < (0 : ℝ)} < u
    rw [h2, measureReal_empty]; exact hu.1

/-- Tail quantile of a deterministic constant `c` equals `c` on `Set.Ioo 0 1`. -/
theorem tailQuantile_const (P : Measure Ω) [IsProbabilityMeasure P] {u : ℝ}
    (hu : u ∈ Set.Ioo (0 : ℝ) 1) (c : ℝ) : tailQuantile P u (fun _ ↦ c) = c := by
  have h := tailQuantile_add_const (P := P) hu (X := (0 : Ω → ℝ)) aemeasurable_const c
  rw [tailQuantile_zero P hu, zero_add] at h
  simpa only [Pi.zero_apply, zero_add] using h

/-- **Positive homogeneity of `tailQuantile`** for `0 ≤ c` and `u ∈ Set.Ioo 0 1`. -/
theorem tailQuantile_const_mul_of_nonneg {P : Measure Ω} [IsProbabilityMeasure P] {u : ℝ}
    (hu : u ∈ Set.Ioo (0 : ℝ) 1) {X : Ω → ℝ} (hX : AEMeasurable X P) {c : ℝ} (hc : 0 ≤ c) :
    tailQuantile P u (fun ω ↦ c * X ω) = c * tailQuantile P u X := by
  have hprob : IsProbabilityMeasure (P.map X) :=
    (Measure.isProbabilityMeasure_map_iff hX).mpr ‹_›
  rw [tailQuantile_apply, tailQuantile_apply,
    show (fun ω ↦ c * X ω) = (fun x ↦ c * x) ∘ X from rfl,
    ← AEMeasurable.map_map_of_aemeasurable (measurable_const_mul c).aemeasurable hX]
  exact Measure.upperQuantile_map_const_mul hc (sub_pos.mpr hu.2) (by linarith [hu.1])

private lemma upperQuantile_ae_eq_quantile_Ioo (μ : Measure ℝ) :
    μ.upperQuantile =ᵐ[volume.restrict (Ioo (0 : ℝ) 1)] μ.quantile := by
  rw [Filter.EventuallyEq, ae_restrict_iff' measurableSet_Ioo]
  filter_upwards [(Measure.monotoneOn_quantile μ).countable_not_continuousWithinAt.ae_notMem
    volume] with t hct ht
  have hcont : ContinuousWithinAt μ.quantile (Ioo (0 : ℝ) 1) t := by
    by_contra h
    exact hct ⟨ht, h⟩
  exact Measure.upperQuantile_eq_quantile_of_continuousWithinAt μ
    (hcont.continuousAt (isOpen_Ioo.mem_nhds ht)).continuousWithinAt

private lemma measurePreserving_sub_one_Ioo (u : ℝ) :
    MeasurePreserving (fun s : ℝ ↦ 1 - s) (volume.restrict (Ioo (0 : ℝ) u))
      (volume.restrict (Ioo (1 - u) 1)) := by
  have hpre : (fun s : ℝ ↦ 1 - s) ⁻¹' Ioo (1 - u) 1 = Ioo (0 : ℝ) u := by
    ext s; simp only [mem_preimage, mem_Ioo]
    exact ⟨fun ⟨h1, h2⟩ ↦ ⟨by linarith, by linarith⟩, fun ⟨h1, h2⟩ ↦ ⟨by linarith, by linarith⟩⟩
  simpa only [hpre] using
    ((volume : Measure ℝ).measurePreserving_sub_left (1 : ℝ)).restrict_preimage
      (measurableSet_Ioo : MeasurableSet (Ioo (1 - u) 1))

private lemma integrableOn_upperQuantile_Ioo_sub_one {P : Measure Ω} [IsProbabilityMeasure P]
    {u : ℝ} (hu : u ∈ Set.Ioo (0 : ℝ) 1) {X : Ω → ℝ} (hX : Integrable X P) :
    IntegrableOn (P.map X).upperQuantile (Ioo (1 - u) 1) := by
  have hprob : IsProbabilityMeasure (P.map X) :=
    (Measure.isProbabilityMeasure_map_iff hX.aemeasurable).mpr ‹_›
  have h_id : Integrable id (P.map X) :=
    (integrable_map_measure aestronglyMeasurable_id hX.aemeasurable).mpr hX
  have hq_int : IntegrableOn (P.map X).quantile (Ioo 0 1) :=
    (Measure.integrableOn_quantile_iff (P.map X)).mpr h_id
  have huq_int : IntegrableOn (P.map X).upperQuantile (Ioo 0 1) :=
    hq_int.congr_fun_ae (upperQuantile_ae_eq_quantile_Ioo (P.map X)).symm
  exact huq_int.mono_set (Ioo_subset_Ioo (sub_pos.mpr hu.2).le le_rfl)

private lemma integrableOn_tailQuantile_Ioo {P : Measure Ω} [IsProbabilityMeasure P]
    {u : ℝ} (hu : u ∈ Set.Ioo (0 : ℝ) 1) {X : Ω → ℝ} (hX : Integrable X P) :
    IntegrableOn (fun s ↦ tailQuantile P s X) (Ioo 0 u) := by
  have h := (measurePreserving_sub_one_Ioo u).integrable_comp_of_integrable
    (integrableOn_upperQuantile_Ioo_sub_one hu hX)
  simp only [IntegrableOn, tailQuantile_apply]
  exact h

/-- **Acerbi–Tasche integral representation of Expected Shortfall via `tailQuantile`**:
for `u ∈ Set.Ioo 0 1` and integrable `X`,
`rvExpectedShortfall P (1 - u) X = u⁻¹ * ∫ s in Set.Ioo 0 u, tailQuantile P s X`. -/
theorem rvExpectedShortfall_eq_setIntegral_tailQuantile {P : Measure Ω} [IsProbabilityMeasure P]
    {u : ℝ} (hu : u ∈ Set.Ioo (0 : ℝ) 1) {X : Ω → ℝ} (hX : Integrable X P) :
    rvExpectedShortfall P (1 - u) X = u⁻¹ * ∫ s in Set.Ioo (0 : ℝ) u, tailQuantile P s X := by
  rw [rvExpectedShortfall_apply, expectedShortfall_apply, sub_sub_cancel]
  congr 1
  have hae : (P.map X).quantile =ᵐ[volume.restrict (Ioo (1 - u) 1)] (P.map X).upperQuantile :=
    ae_restrict_of_ae_restrict_of_subset (Ioo_subset_Ioo (sub_pos.mpr hu.2).le le_rfl)
      (upperQuantile_ae_eq_quantile_Ioo (P.map X)).symm
  have huq_int := integrableOn_upperQuantile_Ioo_sub_one hu hX
  have htq_int := integrableOn_tailQuantile_Ioo hu hX
  have hmp := measurePreserving_sub_one_Ioo u
  have hm_pos : Measurable fun x : ℝ ↦ ENNReal.ofReal ((P.map X).upperQuantile x) :=
    ENNReal.measurable_ofReal.comp (Measure.measurable_upperQuantile _)
  have hm_neg : Measurable fun x : ℝ ↦ ENNReal.ofReal (-((P.map X).upperQuantile x)) :=
    ENNReal.measurable_ofReal.comp (Measure.measurable_upperQuantile _).neg
  rw [integral_congr_ae hae, integral_eq_lintegral_pos_part_sub_lintegral_neg_part huq_int,
    ← hmp.lintegral_comp hm_pos, ← hmp.lintegral_comp hm_neg]
  simp_rw [← tailQuantile_apply]
  rw [← integral_eq_lintegral_pos_part_sub_lintegral_neg_part htq_int]

/-- **Tail quantile lower bound for Expected Shortfall**: for `u ∈ Set.Ioo 0 1` and integrable `X`,
`tailQuantile P u X ≤ rvExpectedShortfall P (1 - u) X`. -/
theorem tailQuantile_le_rvExpectedShortfall {P : Measure Ω} [IsProbabilityMeasure P] {u : ℝ}
    (hu : u ∈ Set.Ioo (0 : ℝ) 1) {X : Ω → ℝ} (hX : Integrable X P) :
    tailQuantile P u X ≤ rvExpectedShortfall P (1 - u) X := by
  have h_int_u := integrableOn_tailQuantile_Ioo hu hX
  have hmono : ∫ _ in Ioo 0 u, tailQuantile P u X ≤ ∫ s in Ioo 0 u, tailQuantile P s X :=
    setIntegral_mono_on (integrableOn_const (by simp)) h_int_u measurableSet_Ioo
      fun s hs ↦ antitoneOn_tailQuantile P X ⟨hs.1, hs.2.trans hu.2⟩ hu hs.2.le
  rw [setIntegral_const, Measure.real, Real.volume_Ioo, sub_zero,
    ENNReal.toReal_ofReal hu.1.le, smul_eq_mul] at hmono
  rw [rvExpectedShortfall_eq_setIntegral_tailQuantile hu hX]
  calc tailQuantile P u X = u⁻¹ * (u * tailQuantile P u X) := by
        rw [← mul_assoc, inv_mul_cancel₀ hu.1.ne', one_mul]
    _ ≤ u⁻¹ * ∫ s in Ioo 0 u, tailQuantile P s X :=
        mul_le_mul_of_nonneg_left hmono (inv_nonneg.mpr hu.1.le)

end TailQuantile

/-! ### Entropic quantile in `EReal` and real-valued specialization -/

section EntropicQuantile

variable {Ω : Type*} [MeasurableSpace Ω]

private lemma ereal_le_of_forall_pos_le_add {a : EReal} {b : ℝ}
    (h : ∀ ε : ℝ, 0 < ε → a ≤ ((b + ε : ℝ) : EReal)) : a ≤ (b : EReal) := by
  cases a using EReal.rec with
  | bot => exact bot_le
  | top => exact absurd (h 1 zero_lt_one) (not_le.mpr (EReal.coe_lt_top _))
  | coe r =>
    rw [EReal.coe_le_coe_iff]
    exact le_of_forall_pos_le_add fun ε hε ↦ EReal.coe_le_coe_iff.mp (h ε hε)

private lemma ereal_coe_mul_le_iff {c : ℝ} (hc : 0 < c) (x y : EReal) :
    (c : EReal) * x ≤ y ↔ x ≤ ((c⁻¹ : ℝ) : EReal) * y := by
  have hc_pos : (0 : EReal) < (c : EReal) := EReal.coe_pos.mpr hc
  have hcinv_pos : (0 : EReal) < ((c⁻¹ : ℝ) : EReal) := EReal.coe_pos.mpr (inv_pos.mpr hc)
  cases x using EReal.rec <;> cases y using EReal.rec
  · simp [EReal.mul_bot_of_pos hc_pos, EReal.mul_bot_of_pos hcinv_pos]
  · simp [EReal.mul_bot_of_pos hc_pos]
  · simp [EReal.mul_bot_of_pos hc_pos, EReal.mul_top_of_pos hcinv_pos]
  · simp [EReal.mul_bot_of_pos hcinv_pos, ← EReal.coe_mul]
  · simp only [← EReal.coe_mul, EReal.coe_le_coe_iff]
    exact ⟨fun h ↦ (le_inv_mul_iff₀ hc).mpr h, fun h ↦ (le_inv_mul_iff₀ hc).mp h⟩
  · simp [EReal.mul_top_of_pos hcinv_pos]
  · simp [EReal.mul_top_of_pos hc_pos, EReal.mul_bot_of_pos hcinv_pos]
  · simp [EReal.mul_top_of_pos hc_pos, ← EReal.coe_mul]
  · simp [EReal.mul_top_of_pos hc_pos, EReal.mul_top_of_pos hcinv_pos]

private lemma ereal_le_coe_mul_iff {c : ℝ} (hc : 0 < c) (x y : EReal) :
    x ≤ (c : EReal) * y ↔ ((c⁻¹ : ℝ) : EReal) * x ≤ y := by
  have := ereal_coe_mul_le_iff (inv_pos.mpr hc) x y
  simpa only [inv_inv] using this.symm

/-- **Entropic quantile** $Q^{\mathrm{ent}}_X(u)$ in `EReal`, guarded by
`Integrable (fun ω ↦ Real.exp (t * X ω)) P` so non-integrable exponential rates contribute `⊤`
rather than Bochner's default `∫ = 0`. -/
noncomputable def entropicQuantile (P : Measure Ω) (u : ℝ) (X : Ω → ℝ) : EReal :=
  ⨅ t : {t : ℝ // 0 < t},
    @ite _ (Integrable (fun ω ↦ Real.exp (t.val * X ω)) P) (Classical.propDecidable _)
      ((t.val⁻¹ * Real.log ((∫ ω, Real.exp (t.val * X ω) ∂P) / u) : ℝ) : EReal) ⊤

/-- Definitional equality for `ProbabilityTheory.entropicQuantile`. -/
lemma entropicQuantile_def (P : Measure Ω) (u : ℝ) (X : Ω → ℝ) :
    entropicQuantile P u X =
      ⨅ t : {t : ℝ // 0 < t},
        @ite _ (Integrable (fun ω ↦ Real.exp (t.val * X ω)) P) (Classical.propDecidable _)
          ((t.val⁻¹ * Real.log ((∫ ω, Real.exp (t.val * X ω) ∂P) / u) : ℝ) : EReal) ⊤ := by rfl

/-- `entropicQuantile` is invariant under `P`-almost-everywhere equality. -/
theorem entropicQuantile_congr_ae {P : Measure Ω} {u : ℝ} {X Y : Ω → ℝ} (hXY : X =ᵐ[P] Y) :
    entropicQuantile P u X = entropicQuantile P u Y := by
  rw [entropicQuantile_def, entropicQuantile_def]
  congr 1; ext t
  have hexp_ae : (fun ω ↦ Real.exp (t.val * X ω)) =ᵐ[P] fun ω ↦ Real.exp (t.val * Y ω) :=
    hXY.mono fun ω hω ↦ by dsimp only; rw [hω]
  rw [integrable_congr hexp_ae, integral_congr_ae hexp_ae]

/-- Upper bound on `entropicQuantile P u X` from any positive exponential rate `t > 0` at which
`ω ↦ Real.exp (t * X ω)` is `P`-integrable. -/
theorem entropicQuantile_le_of_integrable {P : Measure Ω} {u : ℝ} {X : Ω → ℝ} {t : ℝ}
    (ht : 0 < t) (hexp : Integrable (fun ω ↦ Real.exp (t * X ω)) P) :
    entropicQuantile P u X ≤
      ((t⁻¹ * Real.log ((∫ ω, Real.exp (t * X ω) ∂P) / u) : ℝ) : EReal) := by
  rw [entropicQuantile_def]
  exact (iInf_le _ ⟨t, ht⟩).trans_eq (ite_eq_left hexp)

/-- **Chernoff tail-quantile upper bound**: for `u ∈ Set.Ioo 0 1` and `AEMeasurable X P`,
`(tailQuantile P u X : EReal) ≤ entropicQuantile P u X`. -/
theorem tailQuantile_le_entropicQuantile {P : Measure Ω} [IsProbabilityMeasure P] {u : ℝ}
    (hu : u ∈ Set.Ioo (0 : ℝ) 1) {X : Ω → ℝ} (hX : AEMeasurable X P) :
    (tailQuantile P u X : EReal) ≤ entropicQuantile P u X := by
  rw [entropicQuantile_def]
  refine le_iInf fun t ↦ ?_
  by_cases hexp : Integrable (fun ω ↦ Real.exp (t.val * X ω)) P
  · rw [ite_eq_left hexp, EReal.coe_le_coe_iff]
    set q := tailQuantile P u X
    set Xm := hX.mk X
    have hX_ae : X =ᵐ[P] Xm := hX.ae_eq_mk
    have hexp_m : Integrable (fun ω ↦ Real.exp (t.val * Xm ω)) P :=
      hexp.congr (hX_ae.mono fun ω hω ↦ by dsimp only; rw [hω])
    let A : Set Ω := {ω | q ≤ Xm ω}
    have hAm : MeasurableSet A := hX.measurable_mk measurableSet_Ici
    have hA_ae : {ω | q ≤ X ω} =ᵐ[P] A := by
      filter_upwards [hX_ae] with ω hω
      simp only [mem_ofPred_eq, A, hω]
    have huA : u ≤ P.real A := by
      rw [← measureReal_congr hA_ae]
      exact (le_tailQuantile_iff hu hX).mp le_rfl
    have hmarkov : Real.exp (t.val * q) * u ≤ ∫ ω, Real.exp (t.val * X ω) ∂P := by
      calc Real.exp (t.val * q) * u
          ≤ Real.exp (t.val * q) * P.real A :=
            mul_le_mul_of_nonneg_left huA (Real.exp_pos _).le
        _ = ∫ _ in A, Real.exp (t.val * q) ∂P := by
            rw [setIntegral_const, smul_eq_mul, mul_comm]
        _ ≤ ∫ ω in A, Real.exp (t.val * Xm ω) ∂P :=
            setIntegral_mono_on (integrableOn_const (by simp)) hexp_m.integrableOn hAm
              fun ω hω ↦ Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left hω t.property.le)
        _ ≤ ∫ ω, Real.exp (t.val * Xm ω) ∂P :=
            setIntegral_le_integral hexp_m (ae_of_all _ fun _ ↦ (Real.exp_pos _).le)
        _ = ∫ ω, Real.exp (t.val * X ω) ∂P :=
            integral_congr_ae (hX_ae.symm.mono fun ω hω ↦ by dsimp only; rw [hω])
    have hZ_pos : 0 < ∫ ω, Real.exp (t.val * X ω) ∂P := integral_exp_pos hexp
    have hdiv : Real.exp (t.val * q) ≤ (∫ ω, Real.exp (t.val * X ω) ∂P) / u :=
      (le_div_iff₀ hu.1).mpr hmarkov
    have hlog := Real.log_le_log (Real.exp_pos _) hdiv
    rw [Real.log_exp] at hlog
    have hmul := mul_le_mul_of_nonneg_left hlog (inv_nonneg.mpr t.property.le)
    rwa [inv_mul_cancel_left₀ t.property.ne'] at hmul
  · rw [ite_eq_right hexp]; exact le_top

/-- **Expected Shortfall upper bound by entropic quantile**: for `u ∈ Set.Ioo 0 1` and
integrable `X`, `(rvExpectedShortfall P (1 - u) X : EReal) ≤ entropicQuantile P u X`. -/
theorem rvExpectedShortfall_le_entropicQuantile {P : Measure Ω} [IsProbabilityMeasure P] {u : ℝ}
    (hu : u ∈ Set.Ioo (0 : ℝ) 1) {X : Ω → ℝ} (hX : Integrable X P) :
    (rvExpectedShortfall P (1 - u) X : EReal) ≤ entropicQuantile P u X := by
  have hprob : IsProbabilityMeasure (P.map X) :=
    (Measure.isProbabilityMeasure_map_iff hX.aemeasurable).mpr ‹_›
  have h_id : Integrable id (P.map X) :=
    (integrable_map_measure aestronglyMeasurable_id hX.aemeasurable).mpr hX
  have h1u : (1 - u) ∈ Set.Ioo (0 : ℝ) 1 := ⟨sub_pos.mpr hu.2, by linarith [hu.1]⟩
  rw [entropicQuantile_def]
  refine le_iInf fun t ↦ ?_
  by_cases hexp : Integrable (fun ω ↦ Real.exp (t.val * X ω)) P
  · rw [ite_eq_left hexp, EReal.coe_le_coe_iff]
    set Z := ∫ ω, Real.exp (t.val * X ω) ∂P
    have hZ_pos : 0 < Z := integral_exp_pos hexp
    set c : ℝ := t.val⁻¹ * Real.log (Z / u) - t.val⁻¹
    have hru := (isLeast_range_rockafellarUryasevObj h_id h1u).2 ⟨c, rfl⟩
    rw [← rvExpectedShortfall_apply, rockafellarUryasevObj_apply, sub_sub_cancel,
      integral_map hX.aemeasurable (Continuous.aestronglyMeasurable (by fun_prop))] at hru
    have hpt : ∀ ω, max (X ω - c) 0 ≤ t.val⁻¹ * (u / Z * Real.exp (t.val * X ω)) := fun ω ↦ by
      have hmax_exp : max (t.val * X ω - Real.log (Z / u) + 1) 0 ≤
          Real.exp (t.val * X ω - Real.log (Z / u)) := by
        refine max_le ?_ (Real.exp_pos _).le
        linarith [Real.add_one_le_exp (t.val * X ω - Real.log (Z / u))]
      have hfactor : max (X ω - c) 0 =
          t.val⁻¹ * max (t.val * X ω - Real.log (Z / u) + 1) 0 := by
        rw [mul_max_of_nonneg _ _ (inv_nonneg.mpr t.property.le), mul_zero]
        congr 1
        dsimp only [c]
        field_simp [t.property.ne']
        ring
      have hexp_eq : Real.exp (t.val * X ω - Real.log (Z / u)) =
          u / Z * Real.exp (t.val * X ω) := by
        rw [Real.exp_sub, Real.exp_log (div_pos hZ_pos hu.1), div_eq_mul_inv, inv_div, mul_comm]
      rw [hfactor, ← hexp_eq]
      exact mul_le_mul_of_nonneg_left hmax_exp (inv_nonneg.mpr t.property.le)
    have hint_max : Integrable (fun ω ↦ max (X ω - c) 0) P :=
      (hX.sub (integrable_const c)).sup (integrable_zero Ω ℝ P)
    have hint_rhs : Integrable (fun ω ↦ t.val⁻¹ * (u / Z * Real.exp (t.val * X ω))) P :=
      (hexp.const_mul (u / Z)).const_mul t.val⁻¹
    have hint_le : ∫ ω, max (X ω - c) 0 ∂P ≤ t.val⁻¹ * u := by
      refine (integral_mono hint_max hint_rhs hpt).trans_eq ?_
      rw [integral_const_mul, integral_const_mul]
      change t.val⁻¹ * (u / Z * Z) = t.val⁻¹ * u
      rw [div_mul_cancel₀ _ hZ_pos.ne']
    have hmul := mul_le_mul_of_nonneg_left hint_le (inv_nonneg.mpr hu.1.le)
    rw [← mul_assoc, mul_comm u⁻¹ t.val⁻¹, mul_assoc, inv_mul_cancel₀ hu.1.ne', mul_one] at hmul
    linarith
  · rw [ite_eq_right hexp]; exact le_top

/-- **Almost-everywhere monotonicity of `entropicQuantile`** for `0 < u`. -/
theorem entropicQuantile_mono_ae {P : Measure Ω} [IsProbabilityMeasure P] {u : ℝ} (hu : 0 < u)
    {X Y : Ω → ℝ} (hX : AEMeasurable X P) (hXY : X ≤ᵐ[P] Y) :
    entropicQuantile P u X ≤ entropicQuantile P u Y := by
  rw [entropicQuantile_def, entropicQuantile_def]
  refine iInf_mono fun t ↦ ?_
  by_cases hexpY : Integrable (fun ω ↦ Real.exp (t.val * Y ω)) P
  · have hXY_exp : ∀ᵐ ω ∂P, Real.exp (t.val * X ω) ≤ Real.exp (t.val * Y ω) :=
      hXY.mono fun _ hω ↦ Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left hω t.property.le)
    have hexpX : Integrable (fun ω ↦ Real.exp (t.val * X ω)) P :=
      hexpY.mono' ((hX.const_mul t.val).exp.aestronglyMeasurable)
        (hXY_exp.mono fun _ hω ↦ by
          rw [Real.norm_of_nonneg (Real.exp_pos _).le]; exact hω)
    rw [ite_eq_left hexpX, ite_eq_left hexpY, EReal.coe_le_coe_iff]
    refine mul_le_mul_of_nonneg_left (Real.log_le_log (div_pos (integral_exp_pos hexpX) hu) ?_)
      (inv_nonneg.mpr t.property.le)
    exact div_le_div_of_nonneg_right (integral_mono_ae hexpX hexpY hXY_exp) hu.le
  · rw [ite_eq_right hexpY]; exact le_top

private lemma ereal_coe_add_iInf {ι : Type*} (c : ℝ) (f : ι → EReal) :
    (c : EReal) + ⨅ i, f i = ⨅ i, ((c : EReal) + f i) := by
  refine le_antisymm (le_iInf fun i ↦ add_le_add_right (iInf_le f i) _) ?_
  have h : ((-c : ℝ) : EReal) + ⨅ i, ((c : EReal) + f i) ≤ ⨅ i, f i :=
    le_iInf fun i ↦ by
      have hi := add_le_add_right (iInf_le (fun j ↦ (c : EReal) + f j) i) ((-c : ℝ) : EReal)
      rwa [← add_assoc, ← EReal.coe_add, neg_add_cancel, EReal.coe_zero, zero_add] at hi
  have h' := add_le_add_right h (c : EReal)
  rwa [← add_assoc, ← EReal.coe_add, add_neg_cancel, EReal.coe_zero, zero_add] at h'

/-- **Cash-translation equivariance of `entropicQuantile`** for `0 < u`. -/
theorem entropicQuantile_add_const {P : Measure Ω} [IsProbabilityMeasure P] {u : ℝ} (hu : 0 < u)
    (X : Ω → ℝ) (c : ℝ) :
    entropicQuantile P u (fun ω ↦ X ω + c) = (c : EReal) + entropicQuantile P u X := by
  rw [entropicQuantile_def, entropicQuantile_def, ereal_coe_add_iInf]
  congr 1; ext t
  have hrewrite : (fun ω ↦ Real.exp (t.val * (X ω + c))) =
      fun ω ↦ Real.exp (t.val * c) * Real.exp (t.val * X ω) := by
    ext ω; rw [mul_add, Real.exp_add, mul_comm]
  have hint_iff : Integrable (fun ω ↦ Real.exp (t.val * (X ω + c))) P ↔
      Integrable (fun ω ↦ Real.exp (t.val * X ω)) P := by
    rw [hrewrite, integrable_const_mul_iff (isUnit_iff_ne_zero.mpr (Real.exp_pos _).ne')]
  by_cases hexp : Integrable (fun ω ↦ Real.exp (t.val * X ω)) P
  · rw [ite_eq_left (hint_iff.mpr hexp), ite_eq_left hexp, ← EReal.coe_add]
    congr 1
    rw [hrewrite, integral_const_mul, mul_div_assoc,
      Real.log_mul (Real.exp_pos _).ne' (div_pos (integral_exp_pos hexp) hu).ne', Real.log_exp,
      mul_add, inv_mul_cancel_left₀ t.property.ne', add_comm]
  · rw [ite_eq_right (mt hint_iff.mp hexp), ite_eq_right hexp, EReal.coe_add_top]

/-- For `u ∈ Set.Ioc 0 1`, `entropicQuantile P u 0 = 0`. -/
theorem entropicQuantile_zero (P : Measure Ω) [IsProbabilityMeasure P] {u : ℝ}
    (hu : u ∈ Set.Ioc (0 : ℝ) 1) : entropicQuantile P u 0 = 0 := by
  refine le_antisymm ?_ ?_
  · refine ereal_le_of_forall_pos_le_add fun ε hε ↦ ?_
    rw [zero_add]
    set t := (Real.log (1 / u) + 1) / ε
    have hlog_nn : 0 ≤ Real.log (1 / u) := Real.log_nonneg ((one_le_div hu.1).mpr hu.2)
    have ht_pos : 0 < t := div_pos (by linarith) hε
    have hexp : Integrable (fun ω : Ω ↦ Real.exp (t * (0 : Ω → ℝ) ω)) P := by
      simp
    refine (entropicQuantile_le_of_integrable ht_pos hexp).trans ?_
    rw [EReal.coe_le_coe_iff]
    have hint_eq : (∫ ω : Ω, Real.exp (t * (0 : Ω → ℝ) ω) ∂P) / u = 1 / u := by simp [one_div]
    rw [hint_eq]
    have hmul : t⁻¹ * Real.log (1 / u) ≤ ε := by
      rw [inv_mul_le_iff₀ ht_pos]
      have hε_eq : ε * t = Real.log (1 / u) + 1 := by
        dsimp only [t]; exact mul_div_cancel₀ _ hε.ne'
      linarith
    exact hmul
  · rw [entropicQuantile_def]
    refine le_iInf fun t ↦ ?_
    have hexp : Integrable (fun ω : Ω ↦ Real.exp (t.val * (0 : Ω → ℝ) ω)) P := by
      simp
    rw [ite_eq_left hexp, ← EReal.coe_zero, EReal.coe_le_coe_iff]
    have hint_eq : (∫ ω : Ω, Real.exp (t.val * (0 : Ω → ℝ) ω) ∂P) / u = 1 / u := by simp [one_div]
    rw [hint_eq]
    exact mul_nonneg (inv_nonneg.mpr t.property.le) (Real.log_nonneg ((one_le_div hu.1).mpr hu.2))

/-- For `u ∈ Set.Ioc 0 1`, `entropicQuantile P u (fun _ ↦ c) = (c : EReal)`. -/
theorem entropicQuantile_const (P : Measure Ω) [IsProbabilityMeasure P] {u : ℝ}
    (hu : u ∈ Set.Ioc (0 : ℝ) 1) (c : ℝ) : entropicQuantile P u (fun _ ↦ c) = (c : EReal) := by
  simpa using (entropicQuantile_add_const hu.1 (0 : Ω → ℝ) c).trans
    (by rw [entropicQuantile_zero P hu, add_zero])

/-- **Positive homogeneity of `entropicQuantile`** for strictly positive scalars `c > 0`. -/
theorem entropicQuantile_const_mul_of_pos {P : Measure Ω} {u : ℝ} {X : Ω → ℝ} {c : ℝ}
    (hc : 0 < c) :
    entropicQuantile P u (fun ω ↦ c * X ω) = (c : EReal) * entropicQuantile P u X := by
  have hc_pos : (0 : EReal) < (c : EReal) := EReal.coe_pos.mpr hc
  let e : {t : ℝ // 0 < t} ≃ {s : ℝ // 0 < s} :=
    { toFun := fun t ↦ ⟨c * t.val, mul_pos hc t.property⟩
      invFun := fun s ↦ ⟨s.val / c, div_pos s.property hc⟩
      left_inv := fun t ↦ Subtype.ext (by field_simp [hc.ne'])
      right_inv := fun s ↦ Subtype.ext (by field_simp [hc.ne']) }
  have hmul_iInf : ∀ f : {s : ℝ // 0 < s} → EReal,
      (c : EReal) * (⨅ s, f s) = ⨅ s, ((c : EReal) * f s) := fun f ↦ by
    refine le_antisymm ?_ ?_
    · refine le_iInf fun s ↦ mul_le_mul_of_nonneg_left (iInf_le f s) hc_pos.le
    · rw [ereal_le_coe_mul_iff hc]
      refine le_iInf fun s ↦ ?_
      rw [← ereal_le_coe_mul_iff hc]
      exact iInf_le (fun s' ↦ (c : EReal) * f s') s
  rw [entropicQuantile_def, entropicQuantile_def, hmul_iInf]
  refine le_antisymm (le_iInf fun s ↦ ?_) (le_iInf fun t ↦ ?_)
  · refine (iInf_le _ (e.symm s)).trans_eq ?_
    have hmul : (fun ω ↦ Real.exp ((e.symm s).val * (c * X ω))) =
        fun ω ↦ Real.exp (s.val * X ω) := by
      ext ω; simp only [e, Equiv.coe_fn_symm_mk]; congr 1; field_simp [hc.ne']
    rw [hmul]
    by_cases hexp : Integrable (fun ω ↦ Real.exp (s.val * X ω)) P
    · rw [ite_eq_left hexp, ite_eq_left hexp, ← EReal.coe_mul]
      congr 1; simp only [e, Equiv.coe_fn_symm_mk]; field_simp [hc.ne']
    · rw [ite_eq_right hexp, ite_eq_right hexp, EReal.mul_top_of_pos hc_pos]
  · refine (iInf_le _ (e t)).trans_eq ?_
    have hmul : (fun ω ↦ Real.exp ((e t).val * X ω)) =
        fun ω ↦ Real.exp (t.val * (c * X ω)) := by
      ext ω; simp only [e, Equiv.coe_fn_mk]; congr 1; ring
    rw [hmul]
    by_cases hexp : Integrable (fun ω ↦ Real.exp (t.val * (c * X ω))) P
    · rw [ite_eq_left hexp, ite_eq_left hexp, ← EReal.coe_mul]
      congr 1; simp only [e, Equiv.coe_fn_mk]; field_simp [hc.ne']
    · rw [ite_eq_right hexp, ite_eq_right hexp, EReal.mul_top_of_pos hc_pos]

/-- **Subadditivity of `entropicQuantile`** on `Set.Ioo 0 1` via Hölder's inequality at
$t = t_1 t_2 / (t_1 + t_2)$. -/
theorem entropicQuantile_add_le {P : Measure Ω} [IsProbabilityMeasure P] {u : ℝ}
    (hu : u ∈ Set.Ioo (0 : ℝ) 1) {X Y : Ω → ℝ} (hX : AEMeasurable X P) (hY : AEMeasurable Y P) :
    entropicQuantile P u (X + Y) ≤ entropicQuantile P u X + entropicQuantile P u Y := by
  have hX_nbot : entropicQuantile P u X ≠ ⊥ :=
    ne_of_gt ((EReal.bot_lt_coe _).trans_le (tailQuantile_le_entropicQuantile hu hX))
  have hY_nbot : entropicQuantile P u Y ≠ ⊥ :=
    ne_of_gt ((EReal.bot_lt_coe _).trans_le (tailQuantile_le_entropicQuantile hu hY))
  by_cases hX_top : entropicQuantile P u X = ⊤
  · rw [hX_top, EReal.top_add_of_ne_bot hY_nbot]; exact le_top
  by_cases hY_top : entropicQuantile P u Y = ⊤
  · rw [hY_top, EReal.add_top_of_ne_bot hX_nbot]; exact le_top
  set x₀ : ℝ := (entropicQuantile P u X).toReal
  set y₀ : ℝ := (entropicQuantile P u Y).toReal
  have hX_coe : (x₀ : EReal) = entropicQuantile P u X := EReal.coe_toReal hX_top hX_nbot
  have hY_coe : (y₀ : EReal) = entropicQuantile P u Y := EReal.coe_toReal hY_top hY_nbot
  rw [← hX_coe, ← hY_coe, ← EReal.coe_add]
  refine ereal_le_of_forall_pos_le_add fun ε hε ↦ ?_
  have hε2 : 0 < ε / 2 := half_pos hε
  have hX_lt : entropicQuantile P u X < ((x₀ + ε / 2 : ℝ) : EReal) := by
    rw [← hX_coe, EReal.coe_lt_coe_iff]; linarith
  have hY_lt : entropicQuantile P u Y < ((y₀ + ε / 2 : ℝ) : EReal) := by
    rw [← hY_coe, EReal.coe_lt_coe_iff]; linarith
  rw [entropicQuantile_def] at hX_lt hY_lt
  obtain ⟨t₁, ht₁_lt⟩ := iInf_lt_iff.mp hX_lt
  obtain ⟨t₂, ht₂_lt⟩ := iInf_lt_iff.mp hY_lt
  have hexpX : Integrable (fun ω ↦ Real.exp (t₁.val * X ω)) P := by
    by_contra h
    rw [ite_eq_right h] at ht₁_lt
    exact not_top_lt ht₁_lt
  have hexpY : Integrable (fun ω ↦ Real.exp (t₂.val * Y ω)) P := by
    by_contra h
    rw [ite_eq_right h] at ht₂_lt
    exact not_top_lt ht₂_lt
  rw [ite_eq_left hexpX, EReal.coe_lt_coe_iff] at ht₁_lt
  rw [ite_eq_left hexpY, EReal.coe_lt_coe_iff] at ht₂_lt
  set t : ℝ := t₁.val * t₂.val / (t₁.val + t₂.val)
  have hsum_pos : 0 < t₁.val + t₂.val := add_pos t₁.property t₂.property
  have ht_pos : 0 < t := div_pos (mul_pos t₁.property t₂.property) hsum_pos
  set p : ℝ := (t₁.val + t₂.val) / t₂.val
  set q : ℝ := (t₁.val + t₂.val) / t₁.val
  have hp_gt : 1 < p := (one_lt_div t₂.property).mpr (by linarith [t₁.property])
  have hpq : p.HolderConjugate q := Real.holderConjugate_iff.mpr
    ⟨hp_gt, by simp only [p, q]; field_simp [t₁.property.ne', t₂.property.ne']; ring⟩
  let F : Ω → ℝ := fun ω ↦ Real.exp (t * X ω)
  let G : Ω → ℝ := fun ω ↦ Real.exp (t * Y ω)
  have hFp_eq : ∀ ω, F ω ^ p = Real.exp (t₁.val * X ω) := fun ω ↦ by
    simp only [F, p, t, ← Real.exp_mul]; congr 1; field_simp [t₂.property.ne', hsum_pos.ne']
  have hGq_eq : ∀ ω, G ω ^ q = Real.exp (t₂.val * Y ω) := fun ω ↦ by
    simp only [G, q, t, ← Real.exp_mul]; congr 1; field_simp [t₁.property.ne', hsum_pos.ne']
  have hF_lp : MemLp F (ENNReal.ofReal p) P := by
    rw [← integrable_norm_rpow_iff ((hX.const_mul t).exp.aestronglyMeasurable)
      (ENNReal.ofReal_pos.mpr hpq.pos).ne' ENNReal.ofReal_ne_top,
      ENNReal.toReal_ofReal hpq.pos.le]
    have hnorm_eq : (fun ω ↦ ‖F ω‖ ^ p) = fun ω ↦ Real.exp (t₁.val * X ω) := by
      ext ω; rw [Real.norm_of_nonneg (Real.exp_pos _).le, hFp_eq]
    rw [hnorm_eq]; exact hexpX
  have hG_lp : MemLp G (ENNReal.ofReal q) P := by
    rw [← integrable_norm_rpow_iff ((hY.const_mul t).exp.aestronglyMeasurable)
      (ENNReal.ofReal_pos.mpr hpq.symm.pos).ne' ENNReal.ofReal_ne_top,
      ENNReal.toReal_ofReal hpq.symm.pos.le]
    have hnorm_eq : (fun ω ↦ ‖G ω‖ ^ q) = fun ω ↦ Real.exp (t₂.val * Y ω) := by
      ext ω; rw [Real.norm_of_nonneg (Real.exp_pos _).le, hGq_eq]
    rw [hnorm_eq]; exact hexpY
  have hFG_eq : (fun ω ↦ F ω * G ω) = fun ω ↦ Real.exp (t * (X + Y) ω) := by
    ext ω; simp only [F, G, Pi.add_apply, ← Real.exp_add, mul_add]
  have hholder := MeasureTheory.integral_mul_le_Lp_mul_Lq_of_nonneg hpq
    (ae_of_all _ fun _ ↦ (Real.exp_pos _).le) (ae_of_all _ fun _ ↦ (Real.exp_pos _).le)
    hF_lp hG_lp
  have hexpXY : Integrable (fun ω ↦ Real.exp (t * (X + Y) ω)) P := by
    have hpt : ∀ ω, Real.exp (t * (X + Y) ω) ≤
        p⁻¹ * Real.exp (t₁.val * X ω) + q⁻¹ * Real.exp (t₂.val * Y ω) := fun ω ↦ by
      have hgm := Real.geom_mean_le_arith_mean2_weighted (inv_nonneg.mpr hpq.pos.le)
        (inv_nonneg.mpr hpq.symm.pos.le) (Real.exp_pos (t₁.val * X ω)).le
        (Real.exp_pos (t₂.val * Y ω)).le hpq.inv_add_inv_eq_one
      have h1 : Real.exp (t₁.val * X ω) ^ p⁻¹ = F ω := by
        simp only [F, p, t, ← Real.exp_mul]; congr 1; field_simp [t₂.property.ne', hsum_pos.ne']
      have h2 : Real.exp (t₂.val * Y ω) ^ q⁻¹ = G ω := by
        simp only [G, q, t, ← Real.exp_mul]; congr 1; field_simp [t₁.property.ne', hsum_pos.ne']
      rw [h1, h2, congrFun hFG_eq ω] at hgm
      exact hgm
    exact ((hexpX.const_mul p⁻¹).add (hexpY.const_mul q⁻¹)).mono'
      (((hX.add hY).const_mul t).exp.aestronglyMeasurable)
      (ae_of_all _ fun ω ↦ by
        rw [Real.norm_of_nonneg (Real.exp_pos _).le]; exact hpt ω)
  have hF_int_eq : (fun ω ↦ F ω ^ p) = fun ω ↦ Real.exp (t₁.val * X ω) := funext hFp_eq
  have hG_int_eq : (fun ω ↦ G ω ^ q) = fun ω ↦ Real.exp (t₂.val * Y ω) := funext hGq_eq
  change ∫ ω, F ω * G ω ∂P ≤ (∫ ω, F ω ^ p ∂P) ^ (1 / p) * (∫ ω, G ω ^ q ∂P) ^ (1 / q) at hholder
  rw [hFG_eq, hF_int_eq, hG_int_eq] at hholder
  have hZX_pos := integral_exp_pos hexpX
  have hZY_pos := integral_exp_pos hexpY
  have hZXY_pos := integral_exp_pos hexpXY
  have hu_split : u = u ^ (1 / p) * u ^ (1 / q) := by
    rw [← Real.rpow_add hu.1, one_div, one_div, hpq.inv_add_inv_eq_one, Real.rpow_one]
  have hdiv : (∫ ω, Real.exp (t * (X + Y) ω) ∂P) / u ≤
      ((∫ ω, Real.exp (t₁.val * X ω) ∂P) / u) ^ (1 / p) *
        ((∫ ω, Real.exp (t₂.val * Y ω) ∂P) / u) ^ (1 / q) := by
    rw [Real.div_rpow hZX_pos.le hu.1.le, Real.div_rpow hZY_pos.le hu.1.le, div_mul_div_comm,
      ← hu_split]
    exact div_le_div_of_nonneg_right hholder hu.1.le
  have hlog := Real.log_le_log (div_pos hZXY_pos hu.1) hdiv
  rw [Real.log_mul (Real.rpow_pos_of_pos (div_pos hZX_pos hu.1) _).ne'
      (Real.rpow_pos_of_pos (div_pos hZY_pos hu.1) _).ne',
    Real.log_rpow (div_pos hZX_pos hu.1), Real.log_rpow (div_pos hZY_pos hu.1)] at hlog
  have hmul := mul_le_mul_of_nonneg_left hlog (inv_nonneg.mpr ht_pos.le)
  have hinv_p : t⁻¹ * (1 / p) = t₁.val⁻¹ := by
    dsimp only [t, p]; field_simp [t₁.property.ne', t₂.property.ne', hsum_pos.ne']
  have hinv_q : t⁻¹ * (1 / q) = t₂.val⁻¹ := by
    dsimp only [t, q]; field_simp [t₁.property.ne', t₂.property.ne', hsum_pos.ne']
  rw [mul_add, ← mul_assoc, hinv_p, ← mul_assoc, hinv_q] at hmul
  refine (entropicQuantile_le_of_integrable ht_pos hexpXY).trans ?_
  rw [EReal.coe_le_coe_iff]
  linarith

/-- **Exceedance probability bound for `entropicQuantile`**: for `u ∈ Set.Ioc 0 1` and
`AEMeasurable X P`, `P.real {ω | entropicQuantile P u X < (X ω : EReal)} ≤ u`. -/
theorem measureReal_gt_entropicQuantile_le {P : Measure Ω} [IsProbabilityMeasure P] {u : ℝ}
    (hu : u ∈ Set.Ioc (0 : ℝ) 1) {X : Ω → ℝ} (hX : AEMeasurable X P) :
    P.real {ω | entropicQuantile P u X < (X ω : EReal)} ≤ u := by
  rcases eq_or_lt_of_le hu.2 with rfl | hu1
  · exact measureReal_le_one
  · have hu_ioo : u ∈ Set.Ioo (0 : ℝ) 1 := ⟨hu.1, hu1⟩
    have hsub : {ω | entropicQuantile P u X < (X ω : EReal)} ⊆
        {ω | tailQuantile P u X < X ω} := fun ω hω ↦
      EReal.coe_lt_coe_iff.mp ((tailQuantile_le_entropicQuantile hu_ioo hX).trans_lt hω)
    exact (measureReal_mono hsub).trans (measureReal_gt_tailQuantile_le hu_ioo hX)

/-- Real-valued **entropic quantile**, given by `(entropicQuantile P u X).toReal`. -/
noncomputable def entropicQuantileReal (P : Measure Ω) (u : ℝ) (X : Ω → ℝ) : ℝ :=
  (entropicQuantile P u X).toReal

/-- Definitional equality for `ProbabilityTheory.entropicQuantileReal`. -/
lemma entropicQuantileReal_def (P : Measure Ω) (u : ℝ) :
    entropicQuantileReal P u = fun X ↦ (entropicQuantile P u X).toReal := by rfl

/-- Pointwise evaluation of `ProbabilityTheory.entropicQuantileReal`. -/
@[simp, grind =] lemma entropicQuantileReal_apply (P : Measure Ω) (u : ℝ) (X : Ω → ℝ) :
    entropicQuantileReal P u X = (entropicQuantile P u X).toReal := by rfl

/-- **Finiteness and exact real recovery for `entropicQuantile`**: whenever `u ∈ Set.Ioo 0 1`,
`X` is `AEMeasurable`, and `exp (t * X)` is `P`-integrable at some `t > 0`, `entropicQuantile` is
finite and equals `(entropicQuantileReal P u X : EReal)`. -/
theorem entropicQuantile_eq_coe_entropicQuantileReal {P : Measure Ω} [IsProbabilityMeasure P]
    {u : ℝ} (hu : u ∈ Set.Ioo (0 : ℝ) 1) {X : Ω → ℝ} (hX : AEMeasurable X P)
    (hexp : ∃ t > 0, Integrable (fun ω ↦ Real.exp (t * X ω)) P) :
    entropicQuantile P u X = (entropicQuantileReal P u X : EReal) := by
  obtain ⟨t, ht, hint⟩ := hexp
  have hne_bot : entropicQuantile P u X ≠ ⊥ :=
    ne_of_gt ((EReal.bot_lt_coe _).trans_le (tailQuantile_le_entropicQuantile hu hX))
  have hne_top : entropicQuantile P u X ≠ ⊤ :=
    ne_of_lt ((entropicQuantile_le_of_integrable ht hint).trans_lt (EReal.coe_lt_top _))
  rw [entropicQuantileReal_apply, EReal.coe_toReal hne_top hne_bot]

/-- Real-valued tail-quantile upper bound by `entropicQuantileReal`. -/
theorem tailQuantile_le_entropicQuantileReal {P : Measure Ω} [IsProbabilityMeasure P] {u : ℝ}
    (hu : u ∈ Set.Ioo (0 : ℝ) 1) {X : Ω → ℝ} (hX : AEMeasurable X P)
    (hexp : ∃ t > 0, Integrable (fun ω ↦ Real.exp (t * X ω)) P) :
    tailQuantile P u X ≤ entropicQuantileReal P u X := by
  rw [← EReal.coe_le_coe_iff, ← entropicQuantile_eq_coe_entropicQuantileReal hu hX hexp]
  exact tailQuantile_le_entropicQuantile hu hX

/-- Real-valued Expected Shortfall upper bound by `entropicQuantileReal`. -/
theorem rvExpectedShortfall_le_entropicQuantileReal {P : Measure Ω} [IsProbabilityMeasure P]
    {u : ℝ} (hu : u ∈ Set.Ioo (0 : ℝ) 1) {X : Ω → ℝ} (hX : Integrable X P)
    (hexp : ∃ t > 0, Integrable (fun ω ↦ Real.exp (t * X ω)) P) :
    rvExpectedShortfall P (1 - u) X ≤ entropicQuantileReal P u X := by
  rw [← EReal.coe_le_coe_iff,
    ← entropicQuantile_eq_coe_entropicQuantileReal hu hX.aemeasurable hexp]
  exact rvExpectedShortfall_le_entropicQuantile hu hX

end EntropicQuantile

end ProbabilityTheory

/-! ### Submartingale CVaR inequality (Rio 2017, Lemma 2.3) -/

namespace MeasureTheory.Submartingale

open ProbabilityTheory

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {μ : Measure Ω} [IsProbabilityMeasure μ]
  {ℱ : Filtration ℕ mΩ} {S : ℕ → Ω → ℝ}

omit [IsProbabilityMeasure μ] in
private lemma measurable_partialSups_of_submartingale (hS : Submartingale S ℱ μ) (n : ℕ) :
    Measurable (partialSups S n) := by
  induction n with
  | zero =>
    rw [partialSups_zero]
    exact (hS.stronglyAdapted 0).measurable.mono (ℱ.le 0) le_rfl
  | succ k ih =>
    rw [← Order.succ_eq_add_one, partialSups_succ]
    exact ih.max ((hS.stronglyAdapted (k + 1)).measurable.mono (ℱ.le (k + 1)) le_rfl)

/-- **Rio's (2017) submartingale CVaR maximal inequality** (running maximum over `0 ≤ k ≤ n`):
for any nonnegative discrete-time submartingale `S` on a probability space and `u ∈ Set.Ioo 0 1`,
`tailQuantile μ u (partialSups S n) ≤ rvExpectedShortfall μ (1 - u) (S n)`. -/
theorem tailQuantile_partialSups_le_rvExpectedShortfall (hS : Submartingale S ℱ μ) (hS0 : 0 ≤ S)
    (n : ℕ) {u : ℝ} (hu : u ∈ Set.Ioo (0 : ℝ) 1) :
    tailQuantile μ u (partialSups S n) ≤ rvExpectedShortfall μ (1 - u) (S n) := by
  set Mstar : Ω → ℝ := partialSups S n
  have hM_meas : Measurable Mstar := measurable_partialSups_of_submartingale hS n
  have hM_nn : 0 ≤ Mstar := fun ω ↦
    (hS0 0 ω).trans (le_partialSups_of_le (fun k ω' ↦ S k ω') (Nat.zero_le n) ω)
  set q : ℝ := tailQuantile μ u Mstar
  have hq_nn : 0 ≤ q := by
    rw [← tailQuantile_zero μ hu]
    exact tailQuantile_mono_ae hu aemeasurable_const hM_meas.aemeasurable (ae_of_all _ hM_nn)
  let A : Set Ω := {ω | q ≤ Mstar ω}
  have huA : u ≤ μ.real A := (le_tailQuantile_iff hu hM_meas.aemeasurable).mp le_rfl
  have hA_pos : 0 < μ.real A := hu.1.trans_le huA
  have hA_eq : A = {ω | ∃ i ∈ Finset.Iic n, q ≤ S i ω} := by
    ext ω
    simp only [A, Mstar, mem_ofPred_eq, partialSups_apply, Finset.sup'_apply, Finset.le_sup'_iff]
  have hAm : MeasurableSet A := measurableSet_le measurable_const hM_meas
  let q_nn : ℝ≥0 := ⟨q, hq_nn⟩
  have hdoob_enn : (q_nn : ℝ≥0∞) * μ A ≤ ENNReal.ofReal (∫ ω in A, S n ω ∂μ) := by
    rw [hA_eq]
    exact hS.mul_measure_exists_mem_le_le_setIntegral hS0 q_nn
      (F := Finset.Iic n) (T := n) fun i hi ↦ Finset.mem_Iic.mp hi
  have hdoob : q * μ.real A ≤ ∫ ω in A, S n ω ∂μ := by
    have hint_nn : 0 ≤ ∫ ω in A, S n ω ∂μ := setIntegral_nonneg hAm fun ω _ ↦ hS0 n ω
    have htoReal := ENNReal.toReal_mono ENNReal.ofReal_ne_top hdoob_enn
    rwa [ENNReal.toReal_mul, ENNReal.coe_toReal, ← measureReal_def,
      ENNReal.toReal_ofReal hint_nn] at htoReal
  have hSn_int : Integrable (S n) μ := hS.integrable n
  have hSn_meas : AEMeasurable (S n) μ := hSn_int.aemeasurable
  have hprob_map : IsProbabilityMeasure (μ.map (S n)) :=
    (Measure.isProbabilityMeasure_map_iff hSn_meas).mpr ‹_›
  have h_id : Integrable id (μ.map (S n)) :=
    (integrable_map_measure aestronglyMeasurable_id hSn_meas).mpr hSn_int
  have h1u : (1 - u) ∈ Set.Ioo (0 : ℝ) 1 := ⟨sub_pos.mpr hu.2, by linarith [hu.1]⟩
  set t : ℝ := valueAtRisk (μ.map (S n)) (1 - u)
  have hmax_int : Integrable (fun ω ↦ max (S n ω - t) 0) μ :=
    (hSn_int.sub (integrable_const t)).sup (integrable_zero Ω ℝ μ)
  have hset_le : ∫ ω in A, S n ω ∂μ ≤ t * μ.real A + ∫ ω, max (S n ω - t) 0 ∂μ := by
    have h1 : ∫ ω in A, S n ω ∂μ ≤ ∫ ω in A, (t + max (S n ω - t) 0) ∂μ :=
      setIntegral_mono_on hSn_int.integrableOn
        ((integrable_const t).add hmax_int).integrableOn hAm
        fun ω _ ↦ by linarith [le_max_left (S n ω - t) 0]
    have h2 : ∫ ω in A, (t + max (S n ω - t) 0) ∂μ =
        t * μ.real A + ∫ ω in A, max (S n ω - t) 0 ∂μ := by
      rw [integral_add (integrableOn_const (by simp)) hmax_int.integrableOn, setIntegral_const,
        smul_eq_mul, mul_comm]
    have h3 : ∫ ω in A, max (S n ω - t) 0 ∂μ ≤ ∫ ω, max (S n ω - t) 0 ∂μ :=
      setIntegral_le_integral hmax_int (ae_of_all _ fun _ ↦ le_max_right _ _)
    linarith
  have hru_val : t + u⁻¹ * ∫ ω, max (S n ω - t) 0 ∂μ = rvExpectedShortfall μ (1 - u) (S n) := by
    have h := rockafellarUryasevObj_valueAtRisk h_id h1u
    rw [rockafellarUryasevObj_apply, sub_sub_cancel,
      integral_map hSn_meas (Continuous.aestronglyMeasurable (by fun_prop)),
      ← rvExpectedShortfall_apply] at h
    exact h
  have hdiv : q ≤ t + (μ.real A)⁻¹ * ∫ ω, max (S n ω - t) 0 ∂μ := by
    have hmul := mul_le_mul_of_nonneg_left (hdoob.trans hset_le) (inv_nonneg.mpr hA_pos.le)
    have hinv_lhs : (μ.real A)⁻¹ * (q * μ.real A) = q := by field_simp [hA_pos.ne']
    have hinv_rhs : (μ.real A)⁻¹ * (t * μ.real A + ∫ ω, max (S n ω - t) 0 ∂μ) =
        t + (μ.real A)⁻¹ * ∫ ω, max (S n ω - t) 0 ∂μ := by
      rw [mul_add, ← mul_assoc, mul_comm (μ.real A)⁻¹ t, mul_assoc, inv_mul_cancel₀ hA_pos.ne',
        mul_one]
    rwa [hinv_lhs, hinv_rhs] at hmul
  have hint_nn : 0 ≤ ∫ ω, max (S n ω - t) 0 ∂μ :=
    integral_nonneg fun _ ↦ le_max_right _ _
  have hinv_le : (μ.real A)⁻¹ ≤ u⁻¹ := inv_anti₀ hu.1 huA
  calc q ≤ t + (μ.real A)⁻¹ * ∫ ω, max (S n ω - t) 0 ∂μ := hdiv
    _ ≤ t + u⁻¹ * ∫ ω, max (S n ω - t) 0 ∂μ :=
        add_le_add_right (mul_le_mul_of_nonneg_right hinv_le hint_nn) t
    _ = rvExpectedShortfall μ (1 - u) (S n) := hru_val

/-- **Rio's (2017) submartingale CVaR maximal inequality** (running maximum over `1 ≤ i ≤ n`,
defaulting to `0` at `n = 0`): for any nonnegative discrete-time submartingale `S` on a
probability space and `u ∈ Set.Ioo 0 1`, the tail quantile of `max_{1 ≤ i ≤ n} S i` does not
exceed `rvExpectedShortfall μ (1 - u) (S n)`. -/
theorem tailQuantile_finsetMax_le_rvExpectedShortfall (hS : Submartingale S ℱ μ) (hS0 : 0 ≤ S)
    (n : ℕ) {u : ℝ} (hu : u ∈ Set.Ioo (0 : ℝ) 1) :
    tailQuantile μ u (fun ω ↦ if h : 1 ≤ n then
        (Finset.Icc 1 n).sup' (Finset.nonempty_Icc.mpr h) (fun i ↦ S i ω) else 0) ≤
      rvExpectedShortfall μ (1 - u) (S n) := by
  by_cases hn : 1 ≤ n
  · have hfn : (fun ω ↦ if h : 1 ≤ n then
        (Finset.Icc 1 n).sup' (Finset.nonempty_Icc.mpr h) (fun i ↦ S i ω) else 0) =
        fun ω ↦ (Finset.Icc 1 n).sup' (Finset.nonempty_Icc.mpr hn) (fun i ↦ S i ω) :=
      funext fun _ ↦ dite_eq_left hn
    rw [hfn]
    have hM_meas : Measurable (fun ω ↦
        (Finset.Icc 1 n).sup' (Finset.nonempty_Icc.mpr hn) (fun i ↦ S i ω)) := by
      simpa only [← Finset.sup'_apply] using
        Finset.measurable_sup' _ fun i _ ↦ (hS.stronglyAdapted i).measurable.mono (ℱ.le i) le_rfl
    have hps_meas : Measurable (partialSups S n) := measurable_partialSups_of_submartingale hS n
    have hle : (fun ω ↦ (Finset.Icc 1 n).sup' (Finset.nonempty_Icc.mpr hn) (fun i ↦ S i ω)) ≤ᵐ[μ]
        partialSups S n := ae_of_all _ fun ω ↦ by
      refine Finset.sup'_le _ _ fun i hi ↦ ?_
      exact le_partialSups_of_le (fun k ω' ↦ S k ω') (Finset.mem_Icc.mp hi).2 ω
    exact (tailQuantile_mono_ae hu hM_meas.aemeasurable hps_meas.aemeasurable hle).trans
      (hS.tailQuantile_partialSups_le_rvExpectedShortfall hS0 n hu)
  · have hfn : (fun ω ↦ if h : 1 ≤ n then
        (Finset.Icc 1 n).sup' (Finset.nonempty_Icc.mpr h) (fun i ↦ S i ω) else 0) = 0 :=
      funext fun _ ↦ dite_eq_right hn
    rw [hfn, tailQuantile_zero μ hu]
    have h1u : (1 - u) ∈ Set.Ioo (0 : ℝ) 1 := ⟨sub_pos.mpr hu.2, by linarith [hu.1]⟩
    rw [← rvExpectedShortfall_zero (P := μ) h1u]
    exact rvExpectedShortfall_mono_ae h1u (integrable_zero Ω ℝ μ) (hS.integrable n)
      (ae_of_all _ fun ω ↦ hS0 n ω)

end MeasureTheory.Submartingale

/-! ### Sharp witnesses: atom gap, non-subadditivity, and symmetric Bool martingale -/

namespace ProbabilityTheory

section Witnesses

private lemma rvExpectedShortfall_bernoulliBool_eq {p : I} {a b β : ℝ}
    (hβ : β ∈ Set.Ioo (0 : ℝ) 1) :
    let P := bernoulliMeasure true false p
    let X : Bool → ℝ := fun c ↦ if c then b else a
    rvExpectedShortfall P β X =
      valueAtRisk (P.map X) β + (1 - β)⁻¹ *
        ((p : ℝ) * max (b - valueAtRisk (P.map X) β) 0 +
          (1 - (p : ℝ)) * max (a - valueAtRisk (P.map X) β) 0) := by
  intro P X
  have hX_meas : Measurable X := Measurable.of_discrete
  have hX_int : Integrable X P := integrable_bernoulliMeasure true false p X
  have hprob_map : IsProbabilityMeasure (P.map X) :=
    (Measure.isProbabilityMeasure_map_iff hX_meas.aemeasurable).mpr inferInstance
  have h_id : Integrable id (P.map X) :=
    (integrable_map_measure aestronglyMeasurable_id hX_meas.aemeasurable).mpr hX_int
  have h := (rockafellarUryasevObj_valueAtRisk h_id hβ).symm
  rw [rockafellarUryasevObj_apply,
    integral_map hX_meas.aemeasurable (Continuous.aestronglyMeasurable (by fun_prop)),
    integral_bernoulliMeasure] at h
  simpa only [rvExpectedShortfall_apply, X, ite_true, Bool.false_eq_true, ite_false,
    smul_eq_mul] using h

/-- **Atom-gap witness on a fair coin over `Bool`**: for `X = 1_{true}` under
`Ber(true, false, 1 / 2)` at tail level `u = 3 / 4`, Expected Shortfall
`rvExpectedShortfall P (1 - 3 / 4) X = 2 / 3` differs strictly from the naive tail conditional
expectation `(∫ ω in {ω | tailQuantile P (3 / 4) X ≤ X ω}, X ω ∂P) / P.real {...} = 1 / 2`. -/
theorem exists_rvExpectedShortfall_ne_tailConditionalExpectation_bool :
    ∃ (P : Measure Bool) (X : Bool → ℝ),
      IsProbabilityMeasure P ∧
      Measurable X ∧
      tailQuantile P (3 / 4) X = 0 ∧
      rvExpectedShortfall P (1 - 3 / 4) X = 2 / 3 ∧
      (∫ ω in {ω | tailQuantile P (3 / 4) X ≤ X ω}, X ω ∂P) /
        P.real {ω | tailQuantile P (3 / 4) X ≤ X ω} = 1 / 2 ∧
      rvExpectedShortfall P (1 - 3 / 4) X ≠
        (∫ ω in {ω | tailQuantile P (3 / 4) X ≤ X ω}, X ω ∂P) /
          P.real {ω | tailQuantile P (3 / 4) X ≤ X ω} := by
  let p : I := ⟨1 / 2, by norm_num, by norm_num⟩
  let P : Measure Bool := bernoulliMeasure true false p
  let X : Bool → ℝ := fun b ↦ if b then 1 else 0
  have hX_meas : Measurable X := Measurable.of_discrete
  have hq : tailQuantile P (3 / 4) X = 0 := by
    refine tailQuantile_eq_of_le_measureReal_of_gt_lt (by norm_num) hX_meas.aemeasurable ?_ ?_
    · have hset : {b : Bool | (0 : ℝ) ≤ X b} = Set.univ := by
        ext b; cases b <;> simp [X]
      rw [hset, probReal_univ]; norm_num
    · have hset : {b : Bool | (0 : ℝ) < X b} = {true} := by
        ext b; cases b <;> simp [X]
      rw [hset, bernoulliMeasure_real_apply_of_mem_of_notMem p (measurableSet_singleton true)
        rfl (by simp)]
      norm_num [p]
  have hvar : valueAtRisk (P.map X) (1 - 3 / 4) = 0 := by
    rw [valueAtRisk_apply, Measure.quantile_map_finite_eq_iff P X (by norm_num)]
    have hlt : X ⁻¹' Iio (0 : ℝ) = ∅ := by ext b; cases b <;> simp [X]
    have hle : X ⁻¹' Iic (0 : ℝ) = {false} := by ext b; cases b <;> simp [X]
    rw [hlt, hle, measureReal_empty, bernoulliMeasure_real_apply_of_notMem_of_mem p
      (measurableSet_singleton false) (by simp) rfl]
    norm_num [p]
  have hes : rvExpectedShortfall P (1 - 3 / 4) X = 2 / 3 := by
    have h := rvExpectedShortfall_bernoulliBool_eq (p := p) (a := 0) (b := 1)
      (β := 1 - 3 / 4) (by norm_num)
    change rvExpectedShortfall P (1 - 3 / 4) X = _ at h
    rw [h, hvar]
    norm_num [p]
  have hcond : (∫ ω in {ω | tailQuantile P (3 / 4) X ≤ X ω}, X ω ∂P) /
      P.real {ω | tailQuantile P (3 / 4) X ≤ X ω} = 1 / 2 := by
    have hset : {ω | tailQuantile P (3 / 4) X ≤ X ω} = Set.univ := by
      rw [hq]; ext b; cases b <;> simp [X]
    rw [hset, setIntegral_univ, probReal_univ, div_one, integral_bernoulliMeasure]
    norm_num [X, p]
  refine ⟨P, X, inferInstance, hX_meas, hq, hes, hcond, ?_⟩
  rw [hes, hcond]; norm_num

private lemma tailQuantile_uniformOn_fin3_eq {X : Fin 3 → ℝ} {v : ℝ} {s₁ s₂ : Finset (Fin 3)}
    (h₁ : (Finset.univ.filter fun i : Fin 3 ↦ v ≤ X i) = s₁)
    (h₂ : (Finset.univ.filter fun i : Fin 3 ↦ v < X i) = s₂)
    (hb₁ : 1 / 2 ≤ (s₁.card : ℝ) / 3) (hb₂ : (s₂.card : ℝ) / 3 < 1 / 2) :
    tailQuantile (uniformOn (Set.univ : Set (Fin 3))) (1 / 2) X = v := by
  let P := uniformOn (Set.univ : Set (Fin 3))
  let _ : IsProbabilityMeasure P := isProbabilityMeasure_uniformOn Set.finite_univ Set.univ_nonempty
  refine tailQuantile_eq_of_le_measureReal_of_gt_lt (by norm_num)
    (Measurable.of_discrete (f := X)).aemeasurable ?_ ?_
  · have hset : {i : Fin 3 | v ≤ X i} = (s₁ : Set (Fin 3)) := by
      rw [← h₁]; ext i; simp
    rw [hset, Finset.uniformOn_univ_real_finset, Fintype.card_fin]
    exact hb₁
  · have hset : {i : Fin 3 | v < X i} = (s₂ : Set (Fin 3)) := by
      rw [← h₂]; ext i; simp
    rw [hset, Finset.uniformOn_univ_real_finset, Fintype.card_fin]
    exact hb₂

/-- On `Fin 3` with `uniformOn Set.univ`, `1_{0}` has `tailQuantile` `0` at level `1 / 2`. -/
theorem tailQuantile_uniformOn_fin3_zero :
    tailQuantile (uniformOn (Set.univ : Set (Fin 3))) (1 / 2) (Set.indicator {0} 1) = 0 :=
  tailQuantile_uniformOn_fin3_eq (s₁ := Finset.univ) (s₂ := {0})
    (by ext i; fin_cases i <;> simp) (by ext i; fin_cases i <;> simp) (by norm_num) (by norm_num)

/-- On `Fin 3` with `uniformOn Set.univ`, `1_{1}` has `tailQuantile` `0` at level `1 / 2`. -/
theorem tailQuantile_uniformOn_fin3_one :
    tailQuantile (uniformOn (Set.univ : Set (Fin 3))) (1 / 2) (Set.indicator {1} 1) = 0 :=
  tailQuantile_uniformOn_fin3_eq (s₁ := Finset.univ) (s₂ := {1})
    (by ext i; fin_cases i <;> simp) (by ext i; fin_cases i <;> simp) (by norm_num) (by norm_num)

/-- On `Fin 3` with `uniformOn Set.univ`, `1_{0} + 1_{1}` has `tailQuantile` `1` at `1 / 2`. -/
theorem tailQuantile_uniformOn_fin3_add :
    tailQuantile (uniformOn (Set.univ : Set (Fin 3))) (1 / 2)
      (Set.indicator {0} 1 + Set.indicator {1} 1) = 1 :=
  tailQuantile_uniformOn_fin3_eq (s₁ := {0, 1}) (s₂ := ∅)
    (by ext i; fin_cases i <;> simp) (by ext i; fin_cases i <;> simp) (by norm_num) (by norm_num)

/-- **Failure of subadditivity for `tailQuantile`** on `Fin 3` at tail level `1 / 2`. -/
theorem tailQuantile_add_gt_uniformOn_fin3 :
    let P := uniformOn (Set.univ : Set (Fin 3))
    tailQuantile P (1 / 2) (Set.indicator {0} 1) +
      tailQuantile P (1 / 2) (Set.indicator {1} 1) <
        tailQuantile P (1 / 2) (Set.indicator {0} 1 + Set.indicator {1} 1) := by
  dsimp only
  rw [tailQuantile_uniformOn_fin3_zero, tailQuantile_uniformOn_fin3_one,
    tailQuantile_uniformOn_fin3_add]
  norm_num

private def fairCoinFiltrationLocal : Filtration ℕ (inferInstance : MeasurableSpace Bool) where
  seq := fun n ↦ if n = 0 then ⊥ else ⊤
  mono' := fun i j hij ↦ by
    dsimp only; split_ifs with hi hj
    · exact le_rfl
    · exact bot_le
    · omega
    · exact le_rfl
  le' := fun _ _ _ ↦ trivial

private def symBoolMartingale : ℕ → Bool → ℝ :=
  fun n b ↦ if n = 0 then 1 else if b then 2 else 0

private lemma martingale_symBoolMartingale :
    Martingale symBoolMartingale fairCoinFiltrationLocal
      (bernoulliMeasure true false ⟨1 / 2, by norm_num, by norm_num⟩) := by
  let P := bernoulliMeasure true false ⟨1 / 2, by norm_num, by norm_num⟩
  have hadp : StronglyAdapted fairCoinFiltrationLocal symBoolMartingale := fun n ↦ by
    cases n with
    | zero =>
      change StronglyMeasurable[⊥] (symBoolMartingale 0)
      exact stronglyMeasurable_const
    | succ n =>
      change StronglyMeasurable[⊤] (symBoolMartingale (n + 1))
      let : MeasurableSpace Bool := ⊤
      exact Measurable.stronglyMeasurable fun _ _ ↦ trivial
  rw [StronglyAdapted.martingale_iff_setIntegral_eq hadp fun _ ↦
    integrable_bernoulliMeasure _ _ _ _]
  intro s t hst A hA
  cases s with
  | zero =>
    change MeasurableSet[⊥] A at hA
    rcases MeasurableSpace.measurableSet_bot_iff.mp hA with rfl | rfl
    · simp
    · simp only [Measure.restrict_univ]
      cases t with
      | zero => rfl
      | succ t =>
        simp only [symBoolMartingale, ↓reduceIte, Nat.add_eq_zero_iff, one_ne_zero,
          and_false, integral_const, probReal_univ, smul_eq_mul, mul_one,
          integral_bernoulliMeasure]
        norm_num
  | succ s =>
    cases t with
    | zero => omega
    | succ t => rfl

private lemma partialSups_symBoolMartingale_one :
    partialSups symBoolMartingale 1 = fun b ↦ if b then 2 else 1 := by
  ext b
  rw [Pi.partialSups_apply]
  change partialSups (fun k ↦ symBoolMartingale k b) (Order.succ 0) = _
  rw [partialSups_succ, partialSups_zero]
  cases b <;> simp [symBoolMartingale]

private lemma symBoolMartingale_one_eq :
    symBoolMartingale 1 = fun c ↦ if c then (2 : ℝ) else 0 := by
  ext c; simp [symBoolMartingale]

private lemma integral_exp_symBoolMartingale_one (t : ℝ) :
    ∫ ω, Real.exp (t * symBoolMartingale 1 ω) ∂
        (bernoulliMeasure true false ⟨1 / 2, by norm_num, by norm_num⟩) =
      (Real.exp (2 * t) + 1) / 2 := by
  rw [integral_bernoulliMeasure]
  simp only [symBoolMartingale, one_ne_zero, ↓reduceIte, smul_eq_mul, mul_comm t 2]
  norm_num; ring

private lemma rvExpectedShortfall_symBoolMartingale_one {u : ℝ} (hu : u ∈ Set.Ioo (0 : ℝ) 1)
    (hu_le : 1 - u ≤ 1 / 2) :
    rvExpectedShortfall (bernoulliMeasure true false ⟨1 / 2, by norm_num, by norm_num⟩)
      (1 - u) (symBoolMartingale 1) = 1 / u := by
  let p : I := ⟨1 / 2, by norm_num, by norm_num⟩
  let P : Measure Bool := bernoulliMeasure true false p
  have h1u : 1 - u ∈ Set.Ioo (0 : ℝ) 1 := ⟨sub_pos.mpr hu.2, by linarith [hu.1]⟩
  have hvar : valueAtRisk (P.map (symBoolMartingale 1)) (1 - u) = 0 := by
    rw [valueAtRisk_apply, Measure.quantile_map_finite_eq_iff P _ (Ioo_subset_Ioc_self h1u)]
    have hlt : symBoolMartingale 1 ⁻¹' Iio (0 : ℝ) = ∅ := by
      ext b; cases b <;> simp [symBoolMartingale]
    have hle : symBoolMartingale 1 ⁻¹' Iic (0 : ℝ) = {false} := by
      ext b; cases b <;> simp [symBoolMartingale]
    rw [hlt, hle, measureReal_empty, bernoulliMeasure_real_apply_of_notMem_of_mem p
      (measurableSet_singleton false) (by simp) rfl]
    refine ⟨h1u.1, ?_⟩
    change 1 - u ≤ 1 - ((1 / 2 : ℝ))
    linarith
  have h := rvExpectedShortfall_bernoulliBool_eq (p := p) (a := 0) (b := 2) h1u
  rw [← symBoolMartingale_one_eq] at h
  change rvExpectedShortfall P (1 - u) (symBoolMartingale 1) = _ at h
  rw [h, hvar]
  simp only [sub_zero, max_eq_left (by norm_num : (0 : ℝ) ≤ 2), max_self, mul_zero, add_zero,
    sub_sub_cancel, zero_add]
  norm_num [p]

/-- **Symmetric `Bool` martingale witness** for `tailQuantile_partialSups_le_rvExpectedShortfall`
and `rvExpectedShortfall_le_entropicQuantile`: on the fair-coin space `Ber(true, false, 1 / 2)`,
the nonnegative martingale `S` (`S 0 = 1`, `S (n+1) true = 2`, `S (n+1) false = 0`) achieves
strict separation at `(n = 1, u = 3 / 4)` (`1 < 4 / 3 < 3 / 2 ≤ entropicQuantile`) and exact
sharpness at `(n = 1, u = 1 / 2)` (`2 = 2 = entropicQuantile`). -/
theorem exists_symmetric_bool_martingale_tailQuantile_cvar_entropic :
    ∃ (P : Measure Bool) (ℱ : Filtration ℕ (inferInstance : MeasurableSpace Bool))
      (S : ℕ → Bool → ℝ),
      IsProbabilityMeasure P ∧
      Martingale S ℱ P ∧
      0 ≤ S ∧
      tailQuantile P (3 / 4) (partialSups S 1) = 1 ∧
      rvExpectedShortfall P (1 - 3 / 4) (S 1) = 4 / 3 ∧
      ((3 / 2 : ℝ) : EReal) ≤ entropicQuantile P (3 / 4) (S 1) ∧
      tailQuantile P (3 / 4) (partialSups S 1) < rvExpectedShortfall P (1 - 3 / 4) (S 1) ∧
      (rvExpectedShortfall P (1 - 3 / 4) (S 1) : EReal) < entropicQuantile P (3 / 4) (S 1) ∧
      tailQuantile P (1 / 2) (partialSups S 1) = 2 ∧
      rvExpectedShortfall P (1 - 1 / 2) (S 1) = 2 ∧
      entropicQuantile P (1 / 2) (S 1) = (2 : EReal) := by
  let p : I := ⟨1 / 2, by norm_num, by norm_num⟩
  let P : Measure Bool := bernoulliMeasure true false p
  have hS0 : 0 ≤ symBoolMartingale := fun n b ↦ by
    cases n with
    | zero => simp [symBoolMartingale]
    | succ n => cases b <;> simp [symBoolMartingale]
  have hq34 : tailQuantile P (3 / 4) (partialSups symBoolMartingale 1) = 1 := by
    rw [partialSups_symBoolMartingale_one]
    refine tailQuantile_eq_of_le_measureReal_of_gt_lt (by norm_num)
      Measurable.of_discrete.aemeasurable ?_ ?_
    · have hset : {b : Bool | (1 : ℝ) ≤ if b then 2 else 1} = Set.univ := by
        ext b; cases b <;> simp
      rw [hset, probReal_univ]; norm_num
    · have hset : {b : Bool | (1 : ℝ) < if b then 2 else 1} = {true} := by
        ext b; cases b <;> simp
      rw [hset, bernoulliMeasure_real_apply_of_mem_of_notMem p (measurableSet_singleton true)
        rfl (by simp)]
      norm_num [p]
  have hes34 : rvExpectedShortfall P (1 - 3 / 4) (symBoolMartingale 1) = 4 / 3 := by
    rw [show P = bernoulliMeasure true false ⟨1 / 2, by norm_num, by norm_num⟩ from rfl,
      rvExpectedShortfall_symBoolMartingale_one (u := 3 / 4) (by norm_num) (by norm_num)]
    norm_num
  have hent34 : ((3 / 2 : ℝ) : EReal) ≤ entropicQuantile P (3 / 4) (symBoolMartingale 1) := by
    rw [entropicQuantile_def]
    refine le_iInf fun t ↦ ?_
    have hexp : Integrable (fun ω ↦ Real.exp (t.val * symBoolMartingale 1 ω)) P :=
      integrable_bernoulliMeasure _ _ _ _
    rw [ite_eq_left hexp, EReal.coe_le_coe_iff]
    have hint_eq : (∫ ω, Real.exp (t.val * symBoolMartingale 1 ω) ∂P) / (3 / 4 : ℝ) =
        2 / 3 * (Real.exp (2 * t.val) + 1) := by
      rw [integral_exp_symBoolMartingale_one]; ring
    rw [hint_eq]
    rcases le_or_gt t.val 1 with ht1 | ht1
    · have hlog2 : (1 / 2 : ℝ) ≤ Real.log 2 := by
        have h := Real.one_sub_inv_le_log_of_pos (by norm_num : (0 : ℝ) < 2)
        linarith
      have hamgm : Real.exp (4 / 3 * t.val) * ((2 : ℝ) ^ (1 / 3 : ℝ)) ≤
          2 / 3 * (Real.exp (2 * t.val) + 1) := by
        set a : ℝ := Real.exp (2 / 3 * t.val)
        have ha3 : a ^ 3 = Real.exp (2 * t.val) := by
          dsimp only [a]; rw [← Real.exp_natCast_mul]; congr 1; push_cast; ring
        have ha2 : a ^ 2 = Real.exp (4 / 3 * t.val) := by
          dsimp only [a]; rw [← Real.exp_natCast_mul]; congr 1; push_cast; ring
        set r : ℝ := (2 : ℝ) ^ (1 / 3 : ℝ)
        have hr3 : r ^ 3 = 2 := by
          dsimp only [r]
          rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2)]
          norm_num
        have hcube : 3 * (a * a * r) ≤ a ^ 3 + a ^ 3 + r ^ 3 := by
          have ha_pos : 0 < a := Real.exp_pos _
          have hr_pos : 0 < r := Real.rpow_pos_of_pos (by norm_num) _
          have hsq : 0 ≤ (a + a + r) * ((a - r) ^ 2) := by positivity
          nlinarith [sq_nonneg (a - r)]
        rw [ha3, hr3] at hcube
        have hmul_sq : a * a * r = a ^ 2 * r := by ring
        rw [hmul_sq, ha2] at hcube
        linarith
      have hlog := Real.log_le_log (mul_pos (Real.exp_pos _) (Real.rpow_pos_of_pos (by norm_num) _))
        hamgm
      rw [Real.log_mul (Real.exp_pos _).ne' (Real.rpow_pos_of_pos (by norm_num) _).ne',
        Real.log_exp, Real.log_rpow (by norm_num : (0 : ℝ) < 2)] at hlog
      have hmul := mul_le_mul_of_nonneg_left hlog (inv_nonneg.mpr t.property.le)
      have hid1 : t.val⁻¹ * (4 / 3 * t.val) = 4 / 3 := by field_simp [t.property.ne']
      rw [mul_add, hid1] at hmul
      have hinv1 : (1 : ℝ) ≤ t.val⁻¹ := (one_le_inv₀ t.property).mpr ht1
      have hrem : (1 / 6 : ℝ) ≤ t.val⁻¹ * (1 / 3 * Real.log 2) := by
        nlinarith [mul_le_mul_of_nonneg_left hlog2 (by norm_num : (0 : ℝ) ≤ 1 / 3),
          mul_le_mul_of_nonneg_left hinv1 (by positivity : (0 : ℝ) ≤ 1 / 3 * Real.log 2)]
      linarith
    · have hge : 2 / 3 * Real.exp (2 * t.val) ≤ 2 / 3 * (Real.exp (2 * t.val) + 1) := by
        linarith [Real.exp_pos (2 * t.val)]
      have hlog := Real.log_le_log (mul_pos (by norm_num) (Real.exp_pos _)) hge
      rw [Real.log_mul (by norm_num) (Real.exp_pos _).ne', Real.log_exp] at hlog
      have hlog23 : -(1 / 2 : ℝ) ≤ Real.log (2 / 3) := by
        have h := Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 3 / 2)
        rw [show (2 / 3 : ℝ) = (3 / 2)⁻¹ by norm_num, Real.log_inv]
        linarith
      have hinv1 : t.val⁻¹ ≤ 1 := inv_le_one_of_one_le₀ ht1.le
      have hmul := mul_le_mul_of_nonneg_left hlog (inv_nonneg.mpr t.property.le)
      have hid2 : t.val⁻¹ * (2 * t.val) = 2 := by field_simp [t.property.ne']
      rw [mul_add, hid2] at hmul
      have hneg : -(1 / 2 : ℝ) ≤ t.val⁻¹ * Real.log (2 / 3) := by
        have h1 : Real.log (2 / 3) ≤ 0 := Real.log_nonpos (by norm_num) (by norm_num)
        nlinarith [mul_le_mul_of_nonneg_left hinv1 (neg_nonneg.mpr h1)]
      linarith
  refine ⟨P, fairCoinFiltrationLocal, symBoolMartingale, inferInstance,
    martingale_symBoolMartingale, hS0, hq34, hes34, hent34, ?_, ?_, ?_, ?_, ?_⟩
  · rw [hq34, hes34]; norm_num
  · rw [hes34]; exact (EReal.coe_lt_coe_iff.mpr (by norm_num)).trans_le hent34
  · rw [partialSups_symBoolMartingale_one]
    refine tailQuantile_eq_of_le_measureReal_of_gt_lt (by norm_num)
      Measurable.of_discrete.aemeasurable ?_ ?_
    · have hset : {b : Bool | (2 : ℝ) ≤ if b then 2 else 1} = {true} := by
        ext b; cases b <;> simp
      rw [hset, bernoulliMeasure_real_apply_of_mem_of_notMem p (measurableSet_singleton true)
        rfl (by simp)]
    · have hset : {b : Bool | (2 : ℝ) < if b then 2 else 1} = ∅ := by
        ext b; cases b <;> simp
      rw [hset, measureReal_empty]; norm_num
  · rw [show P = bernoulliMeasure true false ⟨1 / 2, by norm_num, by norm_num⟩ from rfl,
      rvExpectedShortfall_symBoolMartingale_one (u := 1 / 2) (by norm_num) (by norm_num)]
    norm_num
  · refine le_antisymm ?_ ?_
    · refine ereal_le_of_forall_pos_le_add fun ε hε ↦ ?_
      set t := (Real.log 2 + 1) / ε
      have ht_pos : 0 < t := div_pos (by linarith [Real.log_pos (by norm_num : (1 : ℝ) < 2)]) hε
      have hexp : Integrable (fun ω ↦ Real.exp (t * symBoolMartingale 1 ω)) P :=
        integrable_bernoulliMeasure _ _ _ _
      refine (entropicQuantile_le_of_integrable ht_pos hexp).trans ?_
      rw [EReal.coe_le_coe_iff]
      have hint_eq : (∫ ω, Real.exp (t * symBoolMartingale 1 ω) ∂P) / (1 / 2 : ℝ) =
          Real.exp (2 * t) + 1 := by
        rw [integral_exp_symBoolMartingale_one]; ring
      rw [hint_eq]
      have hle : Real.exp (2 * t) + 1 ≤ 2 * Real.exp (2 * t) := by
        linarith [(by simpa using Real.exp_le_exp.mpr (by linarith : (0 : ℝ) ≤ 2 * t) :
          (1 : ℝ) ≤ Real.exp (2 * t))]
      have hlog := Real.log_le_log (by positivity) hle
      rw [Real.log_mul (by norm_num) (Real.exp_pos _).ne', Real.log_exp] at hlog
      have hmul := mul_le_mul_of_nonneg_left hlog (inv_nonneg.mpr ht_pos.le)
      have hid3 : t⁻¹ * (2 * t) = 2 := by field_simp [ht_pos.ne']
      rw [mul_add, hid3] at hmul
      have hrem : t⁻¹ * Real.log 2 ≤ ε := by
        rw [inv_mul_le_iff₀ ht_pos]
        have hε_eq : ε * t = Real.log 2 + 1 := by
          dsimp only [t]; exact mul_div_cancel₀ _ hε.ne'
        linarith
      linarith
    · rw [entropicQuantile_def]
      refine le_iInf fun t ↦ ?_
      have hexp : Integrable (fun ω ↦ Real.exp (t.val * symBoolMartingale 1 ω)) P :=
        integrable_bernoulliMeasure _ _ _ _
      rw [ite_eq_left hexp, show (2 : EReal) = ((2 : ℝ) : EReal) from rfl, EReal.coe_le_coe_iff]
      have hint_eq : (∫ ω, Real.exp (t.val * symBoolMartingale 1 ω) ∂P) / (1 / 2 : ℝ) =
          Real.exp (2 * t.val) + 1 := by
        rw [integral_exp_symBoolMartingale_one]; ring
      rw [hint_eq]
      have hlog : 2 * t.val ≤ Real.log (Real.exp (2 * t.val) + 1) := by
        have h := Real.log_le_log (Real.exp_pos _) (by linarith : Real.exp (2 * t.val) ≤
          Real.exp (2 * t.val) + 1)
        rwa [Real.log_exp] at h
      have hmul := mul_le_mul_of_nonneg_left hlog (inv_nonneg.mpr t.property.le)
      have hid4 : t.val⁻¹ * (2 * t.val) = 2 := by field_simp [t.property.ne']
      rwa [hid4] at hmul

end Witnesses

end ProbabilityTheory
