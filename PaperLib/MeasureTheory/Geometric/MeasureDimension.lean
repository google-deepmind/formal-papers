module

public import PaperLib.Dynamics.Torus.HausdorffDimension
public import PaperLib.MeasureTheory.Geometric.PackingMeasure
public import PaperLib.MeasureTheory.Geometric.PointwiseDimension

import Mathlib.MeasureTheory.Covering.Vitali
import TauCeti.MeasureTheory.Measure.Hausdorff

/-!
# Lower and Upper Hausdorff and Packing Dimensions of Measures

This module develops lower and upper Hausdorff dimensions $\underline{\dim}_{\mathrm{H}}(\mu)$,
$\overline{\dim}_{\mathrm{H}}(\mu)$ and lower and upper packing dimensions
$\underline{\dim}_{\mathrm{P}}(\mu)$, $\overline{\dim}_{\mathrm{P}}(\mu)$ of a measure $\mu$ on an
extended metric or pseudometric measurable space $(X, d)$:
$$
  \underline{\dim}_{\mathrm{H}}(\mu) := \inf\{\dim_{\mathrm{H}}(B) : B \text{ measurable},\;
    \mu(B) > 0\}, \qquad
  \overline{\dim}_{\mathrm{H}}(\mu) := \inf\{\dim_{\mathrm{H}}(B) : B \text{ measurable},\;
    \mu(B^c) = 0\},
$$
and analogously for `Metric.packingDim`. For $\mu = 0$, the empty infimum yields
$\underline{\dim}_{\mathrm{H}}(0) = \underline{\dim}_{\mathrm{P}}(0) = \infty$ while
$\overline{\dim}_{\mathrm{H}}(0) = \overline{\dim}_{\mathrm{P}}(0) = 0$, so exact-dimensionality
predicates `HasMeasureHausdorffDim` and `HasMeasurePackingDim` exclude $\mu = 0$.

## Main declarations

- Measure dimensions: `MeasureTheory.lowerMeasureHausdorffDim`,
  `MeasureTheory.upperMeasureHausdorffDim`, `MeasureTheory.HasMeasureHausdorffDim`,
  `MeasureTheory.lowerMeasurePackingDim`, `MeasureTheory.upperMeasurePackingDim`,
  `MeasureTheory.HasMeasurePackingDim`, `_def`/`_iff`/`_eq_iInf_set` APIs, zero-measure guards,
  scaling and absolute-continuity bounds, and
  `MeasureTheory.upperMeasureHausdorffDim_eq_measureHausdorffDim`.
- Tricot hierarchy: `MeasureTheory.lowerMeasureHausdorffDim_le_lowerMeasurePackingDim`,
  `MeasureTheory.upperMeasureHausdorffDim_le_upperMeasurePackingDim`,
  `MeasureTheory.measureHausdorffDim_le_upperMeasurePackingDim`,
  `MeasureTheory.le_of_hasMeasureHausdorffDim_of_hasMeasurePackingDim`, and
  `HasMeasurePackingDim.{lowerMeasureHausdorffDim_le, upperMeasureHausdorffDim_le,
  measureHausdorffDim_le}`.
- Invariance: bi-Lipschitz pushforward (`_map_of_biLipschitz`, `_map_iff_of_biLipschitz`) and
  equivalent-metric invariance (`_eq_of_equiv_metric`, `_iff_of_equiv_metric`).
- Rogers–Taylor–Tricot / Cutler / Frostman theorems (under standard Lean axioms): set-level bounds
  (`packingDim_le_of_forall_upperPointwiseDim_le`,
  `ofReal_le_packingDim_of_forall_le_upperPointwiseDim`,
  `ofReal_le_dimH_of_forall_le_lowerPointwiseDim`, `dimH_le_of_forall_lowerPointwiseDim_le`),
  measure-level one-way and `iff` characterizations, and Cutler's essential-infimum /
  essential-supremum identities (`_eq_liminf_ae`, `_eq_limsup_ae`).
- Witnesses: Dirac masses (`hasMeasureHausdorffDim_dirac`, `hasMeasurePackingDim_dirac`),
  Lebesgue measure on $[0, 1]$ (`hasMeasureHausdorffDim_volume_Icc`,
  `hasMeasurePackingDim_volume_Icc`), and $\lambda|_{[0, 1]} + \delta_2$
  (`not_exists_hasMeasureHausdorffDim_volume_Icc_add_dirac`,
  `not_exists_hasMeasurePackingDim_volume_Icc_add_dirac`).
-/

@[expose] public section

open Filter Function Metric Set TopologicalSpace
open scoped ENNReal MeasureTheory NNReal Topology

namespace MeasureTheory

/-! ### Private Helpers -/

section PrivateHelpers

private lemma ofReal_le_of_forall_pos_lt {s : ℝ} {d : ℝ≥0∞}
    (h : ∀ a : ℝ, 0 < a → a < s → ENNReal.ofReal a ≤ d) : ENNReal.ofReal s ≤ d := by
  by_cases hs : s ≤ 0
  · rw [ENNReal.ofReal_eq_zero.mpr hs]; exact zero_le
  push Not at hs; refine le_of_forall_lt_imp_le_of_dense fun a ha ↦ ?_
  by_cases ha0 : a = 0
  · rw [ha0]; exact zero_le
  have hatop : a ≠ ⊤ := ne_top_of_lt ha
  have halt : a.toReal < s := by
    simpa [ENNReal.toReal_ofReal hs.le] using
      (ENNReal.toReal_lt_toReal hatop ENNReal.ofReal_ne_top).mpr ha
  rw [← ENNReal.ofReal_toReal hatop]; exact h a.toReal (ENNReal.toReal_pos ha0 hatop) halt

private lemma le_ofReal_of_forall_gt {s : ℝ} (hs : 0 ≤ s) {d : ℝ≥0∞}
    (h : ∀ t : ℝ, s < t → d ≤ ENNReal.ofReal t) : d ≤ ENNReal.ofReal s :=
  ENNReal.le_of_forall_pos_le_add fun ε hε _ ↦
    (h (s + ε) (by linarith [NNReal.coe_pos.mpr hε])).trans_eq
      (by rw [ENNReal.ofReal_add hs (NNReal.coe_nonneg ε), ENNReal.ofReal_coe_nnreal])

private lemma eq_of_ofReal_le_iff {a b : ℝ≥0∞}
    (h : ∀ s : ℝ, 0 ≤ s → (ENNReal.ofReal s ≤ a ↔ ENNReal.ofReal s ≤ b)) : a = b := by
  refine le_antisymm ?_ ?_ <;> by_contra! hlt
  · obtain ⟨c, hbc, hca⟩ := ENNReal.lt_iff_exists_nnreal_btwn.mp hlt
    exact hbc.not_ge (by simpa using (h c c.coe_nonneg).mp (by simpa using hca.le))
  · obtain ⟨c, hac, hcb⟩ := ENNReal.lt_iff_exists_nnreal_btwn.mp hlt
    exact hac.not_ge (by simpa using (h c c.coe_nonneg).mpr (by simpa using hcb.le))

private lemma eq_of_le_ofReal_iff {a b : ℝ≥0∞}
    (h : ∀ s : ℝ, 0 ≤ s → (a ≤ ENNReal.ofReal s ↔ b ≤ ENNReal.ofReal s)) : a = b := by
  refine le_antisymm ?_ ?_ <;> by_contra! hlt
  · obtain ⟨c, hbc, hca⟩ := ENNReal.lt_iff_exists_nnreal_btwn.mp hlt
    exact hca.not_ge (by simpa using (h c c.coe_nonneg).mpr (by simpa using hbc.le))
  · obtain ⟨c, hac, hcb⟩ := ENNReal.lt_iff_exists_nnreal_btwn.mp hlt
    exact hcb.not_ge (by simpa using (h c c.coe_nonneg).mp (by simpa using hac.le))

private lemma tendsto_mul_div_add_one (s : ℝ) :
    Tendsto (fun n : ℕ ↦ s * ((n : ℝ) / ((n : ℝ) + 1))) atTop (𝓝 s) := by
  have hdiv : Tendsto (fun n : ℕ ↦ (n : ℝ) / ((n : ℝ) + 1)) atTop (𝓝 1) := by
    have h1 : (fun n : ℕ ↦ (n : ℝ) / ((n : ℝ) + 1)) = fun n : ℕ ↦ 1 - 1 / ((n : ℝ) + 1) := by
      ext n; field_simp; ring
    rw [h1]; simpa using (tendsto_const_nhds (x := (1 : ℝ))).sub
      tendsto_one_div_add_atTop_nhds_zero_nat
  simpa using hdiv.const_mul s

private lemma ofReal_le_liminf_ae_iff {X : Type*} [MeasurableSpace X] {μ : Measure X}
    {f : X → ℝ≥0∞} {s : ℝ} (hs : 0 ≤ s) :
    ENNReal.ofReal s ≤ Filter.liminf f (ae μ) ↔ ∀ᵐ x ∂μ, ENNReal.ofReal s ≤ f x := by
  refine ⟨fun h ↦ ?_, fun h ↦ Filter.le_liminf_of_le (by isBoundedDefault) h⟩
  rcases eq_or_lt_of_le hs with rfl | hs_pos
  · simp
  have hall : ∀ n : ℕ, ∀ᵐ x ∂μ, ENNReal.ofReal (s * ((n : ℝ) / ((n : ℝ) + 1))) < f x := fun n ↦
    Filter.eventually_lt_of_lt_liminf <| ((ENNReal.ofReal_lt_ofReal_iff hs_pos).mpr <| by
      have h1 : (n : ℝ) / ((n : ℝ) + 1) < 1 := (div_lt_one (by positivity)).mpr (by linarith)
      nlinarith).trans_le h
  filter_upwards [ae_all_iff.mpr hall] with x hx
  exact le_of_tendsto ((ENNReal.continuous_ofReal.tendsto s).comp (tendsto_mul_div_add_one s))
    (Eventually.of_forall fun n ↦ (hx n).le)

private lemma limsup_ae_le_ofReal_iff {X : Type*} [MeasurableSpace X] {μ : Measure X}
    {f : X → ℝ≥0∞} {s : ℝ} (hs : 0 ≤ s) :
    Filter.limsup f (ae μ) ≤ ENNReal.ofReal s ↔ ∀ᵐ x ∂μ, f x ≤ ENNReal.ofReal s := by
  refine ⟨fun h ↦ ?_, fun h ↦ Filter.limsup_le_of_le (by isBoundedDefault) h⟩
  have hall : ∀ n : ℕ, ∀ᵐ x ∂μ, f x < ENNReal.ofReal (s + 1 / ((n : ℝ) + 1)) := fun n ↦ by
    have hpos : (0 : ℝ) < 1 / ((n : ℝ) + 1) := by positivity
    exact Filter.eventually_lt_of_limsup_lt <| h.trans_lt
      ((ENNReal.ofReal_lt_ofReal_iff (by linarith)).mpr (by linarith))
  filter_upwards [ae_all_iff.mpr hall] with x hx
  have hadd : Tendsto (fun n : ℕ ↦ s + 1 / ((n : ℝ) + 1)) atTop (𝓝 s) := by
    simpa [one_div] using (tendsto_const_nhds (x := s)).add tendsto_one_div_add_atTop_nhds_zero_nat
  exact ge_of_tendsto ((ENNReal.continuous_ofReal.tendsto s).comp hadd)
    (Eventually.of_forall fun n ↦ (hx n).le)

private lemma exists_nat_of_eventually_nhdsGT_zero {p : ℝ → Prop}
    (h : ∀ᶠ r : ℝ in 𝓝[>] 0, p r) :
    ∃ m : ℕ, ∀ r : ℝ, 0 < r → r ≤ 1 / ((m : ℝ) + 1) → p r := by
  rw [eventually_nhdsWithin_iff, Metric.eventually_nhds_iff] at h
  obtain ⟨δ, hδ_pos, hδ⟩ := h; obtain ⟨m, hm⟩ := exists_nat_one_div_lt hδ_pos
  exact ⟨m, fun r hr0 hrm ↦
    hδ (by rw [Real.dist_eq, sub_zero, abs_of_pos hr0]; exact hrm.trans_lt hm) hr0⟩

private lemma measure_pos_of_compl_eq_zero {X : Type*} [MeasurableSpace X] {μ : Measure X}
    (hμ : μ ≠ 0) {B : Set X} (hB : MeasurableSet B) (hBc : μ Bᶜ = 0) : 0 < μ B := by
  have huniv : μ Set.univ ≠ 0 := mt Measure.measure_univ_eq_zero.mp hμ
  have hsum := measure_add_measure_compl hB (μ := μ)
  rw [hBc, add_zero] at hsum; exact pos_iff_ne_zero.mpr (hsum ▸ huniv)

private lemma exists_measurableSet_subset_of_compl_eq_zero {X : Type*} [MeasurableSpace X]
    {μ : Measure X} {B : Set X} (hBc : μ Bᶜ = 0) :
    ∃ C : Set X, MeasurableSet C ∧ C ⊆ B ∧ μ Cᶜ = 0 :=
  ⟨(toMeasurable μ Bᶜ)ᶜ, (measurableSet_toMeasurable μ Bᶜ).compl,
    compl_subset_comm.mp (subset_toMeasurable μ Bᶜ), by rw [compl_compl, measure_toMeasurable, hBc]⟩

private lemma exists_pos_measure_inter_of_subset_iUnion {X : Type*} [MeasurableSpace X]
    {μ : Measure X} {E : Set X} (hμE : 0 < μ E) {F : ℕ → Set X} (hcov : E ⊆ ⋃ n, F n) :
    ∃ n : ℕ, 0 < μ (E ∩ F n) := by
  by_contra! hzero
  have hsub : E ⊆ ⋃ n, E ∩ F n := fun x hx ↦
    let ⟨n, hn⟩ := mem_iUnion.mp (hcov hx); mem_iUnion.mpr ⟨n, hx, hn⟩
  have h0 : (∑' n, μ (E ∩ F n)) = 0 := tsum_eq_zero_iff.mpr fun n ↦ nonpos_iff_eq_zero.mp (hzero n)
  exact hμE.ne' (nonpos_iff_eq_zero.mp (h0 ▸ (measure_mono hsub).trans (measure_iUnion_le _)))

private lemma measure_sdiff_pos_of_null {X : Type*} [MeasurableSpace X] {μ : Measure X}
    {B N : Set X} (hB : 0 < μ B) (hN : μ N = 0) : 0 < μ (B \ N) := by
  classical
  refine pos_iff_ne_zero.mpr fun h0 ↦ hB.ne' (nonpos_iff_eq_zero.mp ?_)
  calc μ B ≤ μ (B \ N ∪ N) := measure_mono fun x hx ↦
        if hxN : x ∈ N then Or.inr hxN else Or.inl ⟨hx, hxN⟩
    _ ≤ μ (B \ N) + μ N := measure_union_le _ _
    _ = 0 := by simp [h0, hN]

private lemma exists_measurableSet_superset_of_outer {X : Type*} [MeasurableSpace X]
    (dim : Set X → ℝ≥0∞) (m : ℝ≥0 → Measure X)
    (hm_zero : ∀ s : ℝ≥0, ∀ S : Set X, dim S < s → m s S = 0)
    (hdim_le : ∀ s : ℝ≥0, ∀ S : Set X, m s S = 0 → dim S ≤ s) (B : Set X) :
    ∃ G : Set X, MeasurableSet G ∧ B ⊆ G ∧ dim G ≤ dim B := by
  by_cases htop : dim B = ⊤
  · exact ⟨Set.univ, MeasurableSet.univ, subset_univ B, htop ▸ le_top⟩
  let q : ℕ → ℝ≥0 := fun n ↦ (dim B).toNNReal + ((n + 1 : ℕ) : ℝ≥0)⁻¹
  have hlt : ∀ n, dim B < (q n : ℝ≥0∞) := fun n ↦ by
    have hpos : (0 : ℝ≥0∞) < (((((n + 1 : ℕ) : ℝ≥0)⁻¹ : ℝ≥0) : ℝ≥0∞)) :=
      ENNReal.coe_pos.mpr (inv_pos.mpr (Nat.cast_pos.mpr (Nat.succ_pos n)))
    calc dim B = ((dim B).toNNReal : ℝ≥0∞) := (ENNReal.coe_toNNReal htop).symm
      _ < ((dim B).toNNReal : ℝ≥0∞) + (((((n + 1 : ℕ) : ℝ≥0)⁻¹ : ℝ≥0) : ℝ≥0∞)) :=
          ENNReal.lt_add_right ENNReal.coe_ne_top hpos.ne'
      _ = (q n : ℝ≥0∞) := (ENNReal.coe_add _ _).symm
  let G : Set X := ⋂ n : ℕ, toMeasurable (m (q n)) B
  refine ⟨G, MeasurableSet.iInter fun n ↦ measurableSet_toMeasurable _ B,
    subset_iInter fun n ↦ subset_toMeasurable _ B, ?_⟩
  have hle : ∀ n : ℕ, dim G ≤ (q n : ℝ≥0∞) := fun n ↦ hdim_le (q n) G <|
    measure_mono_null (iInter_subset _ n) (by rw [measure_toMeasurable]; exact hm_zero _ _ (hlt n))
  refine ENNReal.le_of_forall_pos_le_add fun ε hε _ ↦ ?_
  obtain ⟨n, hn⟩ := exists_nat_one_div_lt (NNReal.coe_pos.mpr hε)
  have hinv : (((n + 1 : ℕ) : ℝ≥0)⁻¹ : ℝ≥0) ≤ ε := by
    exact_mod_cast (by simpa [one_div] using hn.le : ((n + 1 : ℕ) : ℝ)⁻¹ ≤ (ε : ℝ))
  refine (hle n).trans ?_
  rw [ENNReal.coe_add, ENNReal.coe_toNNReal htop]
  exact add_le_add le_rfl (ENNReal.coe_le_coe.mpr hinv)

private lemma ofReal_mul_rpow_eq {c r t : ℝ} (hc : 0 < c) (hr : 0 < r) :
    ENNReal.ofReal (c * r) ^ t = ENNReal.ofReal (c ^ t) * ENNReal.ofReal (r ^ t) := by
  rw [ENNReal.ofReal_rpow_of_pos (mul_pos hc hr), Real.mul_rpow hc.le hr.le,
    ENNReal.ofReal_mul (Real.rpow_pos_of_pos hc t).le]

private lemma ofReal_le_lower_iff_aux {X : Type*} [MeasurableSpace X] {μ : Measure X}
    {dim : Set X → ℝ≥0∞} {f : X → ℝ≥0∞} (hf : Measurable f)
    (hup : ∀ {t : ℝ}, 0 ≤ t → ∀ {E : Set X}, (∀ x ∈ E, f x ≤ ENNReal.ofReal t) →
      dim E ≤ ENNReal.ofReal t)
    (hlo : ∀ {s : ℝ}, (∀ᵐ x ∂μ, ENNReal.ofReal s ≤ f x) →
      ENNReal.ofReal s ≤ ⨅ (B : Set X) (_ : MeasurableSet B) (_ : 0 < μ B), dim B)
    {s : ℝ} (hs : 0 ≤ s) :
    ENNReal.ofReal s ≤ (⨅ (B : Set X) (_ : MeasurableSet B) (_ : 0 < μ B), dim B) ↔
      ∀ᵐ x ∂μ, ENNReal.ofReal s ≤ f x := by
  refine ⟨fun hle ↦ ?_, hlo⟩
  rcases eq_or_lt_of_le hs with rfl | hs_pos
  · simp
  have hnull : ∀ n : ℕ, μ {x : X | f x ≤ ENNReal.ofReal (s * ((n : ℝ) / ((n : ℝ) + 1)))} = 0 := by
    intro n; set tn : ℝ := s * ((n : ℝ) / ((n : ℝ) + 1))
    have htn_lt : tn < s := by
      have h1 : (n : ℝ) / ((n : ℝ) + 1) < 1 := (div_lt_one (by positivity)).mpr (by linarith)
      dsimp [tn]; nlinarith
    let En : Set X := {x : X | f x ≤ ENNReal.ofReal tn}
    by_contra hne0
    have hEn : MeasurableSet En := hf measurableSet_Iic
    have hdim : (⨅ (B : Set X) (_ : MeasurableSet B) (_ : 0 < μ B), dim B) ≤ ENNReal.ofReal tn :=
      (iInf_le_of_le En <| iInf_le_of_le hEn <| iInf_le _ (pos_iff_ne_zero.mpr hne0)).trans
        (hup (by positivity) fun _ hx ↦ hx)
    exact ((ENNReal.ofReal_lt_ofReal_iff hs_pos).mpr htn_lt).not_ge (hle.trans hdim)
  have hcov : {x : X | ¬ ENNReal.ofReal s ≤ f x} ⊆
      ⋃ n : ℕ, {x : X | f x ≤ ENNReal.ofReal (s * ((n : ℝ) / ((n : ℝ) + 1)))} := fun x hx ↦ by
    obtain ⟨c, hxc, hcs⟩ := ENNReal.lt_iff_exists_nnreal_btwn.mp (not_le.mp hx)
    have hcs_real : (c : ℝ) < s := (ENNReal.ofReal_lt_ofReal_iff hs_pos).mp (by simpa using hcs)
    obtain ⟨n, hn⟩ := ((tendsto_mul_div_add_one s).eventually (lt_mem_nhds hcs_real)).exists
    exact mem_iUnion.mpr ⟨n, hxc.le.trans (by
      rw [← ENNReal.ofReal_coe_nnreal]; exact ENNReal.ofReal_le_ofReal hn.le)⟩
  exact ae_iff.mpr (measure_mono_null hcov (measure_iUnion_null hnull))

private lemma upper_le_ofReal_iff_aux {X : Type*} [MeasurableSpace X] {μ : Measure X}
    {dim : Set X → ℝ≥0∞} {f : X → ℝ≥0∞} (hmono : Monotone dim)
    (hlo : ∀ {t : ℝ} {E : Set X}, 0 < μ E → (∀ x ∈ E, ENNReal.ofReal t ≤ f x) →
      ENNReal.ofReal t ≤ dim E)
    (hup : ∀ {s : ℝ}, 0 ≤ s → (∀ᵐ x ∂μ, f x ≤ ENNReal.ofReal s) →
      (⨅ (B : Set X) (_ : MeasurableSet B) (_ : μ Bᶜ = 0), dim B) ≤ ENNReal.ofReal s)
    {s : ℝ} (hs : 0 ≤ s) :
    (⨅ (B : Set X) (_ : MeasurableSet B) (_ : μ Bᶜ = 0), dim B) ≤ ENNReal.ofReal s ↔
      ∀ᵐ x ∂μ, f x ≤ ENNReal.ofReal s := by
  refine ⟨fun hle ↦ ?_, hup hs⟩
  have hnull : ∀ n : ℕ, μ {x : X | ENNReal.ofReal (s + 1 / ((n : ℝ) + 1)) ≤ f x} = 0 := by
    intro n; have hpos : (0 : ℝ) < 1 / ((n : ℝ) + 1) := by positivity
    set tn : ℝ := s + 1 / ((n : ℝ) + 1); have hst : s < tn := by dsimp [tn]; linarith
    by_contra hne0
    have htn_le : ENNReal.ofReal tn ≤
        ⨅ (B : Set X) (_ : MeasurableSet B) (_ : μ Bᶜ = 0), dim B :=
      le_iInf₂ fun B _ ↦ le_iInf fun hBc ↦ by
        have hpos : 0 < μ ({x : X | ENNReal.ofReal tn ≤ f x} ∩ B) := by
          simpa [Set.sdiff_eq, compl_compl] using
            measure_sdiff_pos_of_null (pos_iff_ne_zero.mpr hne0) hBc
        exact (hlo hpos fun _ hx ↦ hx.1).trans (hmono inter_subset_right)
    exact ((ENNReal.ofReal_lt_ofReal_iff (hs.trans_lt hst)).mpr hst).not_ge (htn_le.trans hle)
  have hcov : {x : X | ¬ f x ≤ ENNReal.ofReal s} ⊆
      ⋃ n : ℕ, {x : X | ENNReal.ofReal (s + 1 / ((n : ℝ) + 1)) ≤ f x} := fun x hx ↦ by
    obtain ⟨c, hsc, hcx⟩ := ENNReal.lt_iff_exists_nnreal_btwn.mp (not_le.mp hx)
    have hc_pos : (0 : ℝ) < c := NNReal.coe_pos.mpr (ENNReal.coe_pos.mp (zero_le.trans_lt hsc))
    have hsc_real : s < (c : ℝ) := (ENNReal.ofReal_lt_ofReal_iff hc_pos).mp (by simpa using hsc)
    obtain ⟨n, hn⟩ := exists_nat_one_div_lt (sub_pos.mpr hsc_real)
    have hle_c : s + 1 / ((n : ℝ) + 1) ≤ (c : ℝ) := by linarith
    exact mem_iUnion.mpr ⟨n, (ENNReal.ofReal_le_ofReal hle_c).trans
      (by simpa [ENNReal.ofReal_coe_nnreal] using hcx.le)⟩
  exact ae_iff.mpr (measure_mono_null hcov (measure_iUnion_null hnull))

private lemma exists_fin_ball_of_locallyFinite {X : Type*} [PseudoMetricSpace X]
    [MeasurableSpace X] (μ : Measure X) [IsLocallyFiniteMeasure μ] (x : X) :
    ∃ r₀ > 0, μ (Metric.ball x r₀) < ⊤ := by
  obtain ⟨U, hU_nhds, hU_lt⟩ := μ.finiteAt_nhds x
  obtain ⟨r₀, hr₀_pos, hr₀_sub⟩ := Metric.mem_nhds_iff.mp hU_nhds
  exact ⟨r₀, hr₀_pos, (measure_mono hr₀_sub).trans_lt hU_lt⟩

end PrivateHelpers

/-! ### Lower and Upper Hausdorff Dimensions of Measures -/

section HausdorffMeasureDimension

variable {X : Type*} [EMetricSpace X] [MeasurableSpace X]

/-- Lower Hausdorff dimension $\underline{\dim}_{\mathrm{H}}(\mu) :=
\inf\{\dim_{\mathrm{H}}(B) : B \text{ measurable},\; \mu(B) > 0\}$. Equals `⊤` when $\mu = 0$. -/
noncomputable def lowerMeasureHausdorffDim (μ : Measure X) : ℝ≥0∞ :=
  ⨅ (B : Set X) (_ : MeasurableSet B) (_ : 0 < μ B), dimH B

/-- Definitional unfolding of `MeasureTheory.lowerMeasureHausdorffDim`. -/
theorem lowerMeasureHausdorffDim_def (μ : Measure X) :
    lowerMeasureHausdorffDim μ =
      ⨅ (B : Set X) (_ : MeasurableSet B) (_ : 0 < μ B), dimH B := rfl

/-- Upper Hausdorff dimension $\overline{\dim}_{\mathrm{H}}(\mu) :=
\inf\{\dim_{\mathrm{H}}(B) : B \text{ measurable},\; \mu(B^c) = 0\}$. Equals `0` when $\mu = 0$. -/
noncomputable def upperMeasureHausdorffDim (μ : Measure X) : ℝ≥0∞ :=
  ⨅ (B : Set X) (_ : MeasurableSet B) (_ : μ Bᶜ = 0), dimH B

/-- Definitional unfolding of `MeasureTheory.upperMeasureHausdorffDim`. -/
theorem upperMeasureHausdorffDim_def (μ : Measure X) :
    upperMeasureHausdorffDim μ =
      ⨅ (B : Set X) (_ : MeasurableSet B) (_ : μ Bᶜ = 0), dimH B := rfl

/-- Exact Hausdorff dimensionality: $\underline{\dim}_{\mathrm{H}}(\mu) = d$ and
$\overline{\dim}_{\mathrm{H}}(\mu) = d$. -/
def HasMeasureHausdorffDim (μ : Measure X) (d : ℝ≥0∞) : Prop :=
  lowerMeasureHausdorffDim μ = d ∧ upperMeasureHausdorffDim μ = d

/-- Definitional unfolding of `MeasureTheory.HasMeasureHausdorffDim`. -/
theorem hasMeasureHausdorffDim_def (μ : Measure X) (d : ℝ≥0∞) :
    HasMeasureHausdorffDim μ d =
      (lowerMeasureHausdorffDim μ = d ∧ upperMeasureHausdorffDim μ = d) := rfl

/-- Characterization of `HasMeasureHausdorffDim` as matching lower and upper dimensions. -/
@[simp, grind =] theorem hasMeasureHausdorffDim_iff {μ : Measure X} {d : ℝ≥0∞} :
    HasMeasureHausdorffDim μ d ↔
      lowerMeasureHausdorffDim μ = d ∧ upperMeasureHausdorffDim μ = d := Iff.rfl

/-- The lower Hausdorff dimension of the zero measure is `⊤`. -/
@[simp, grind =] theorem lowerMeasureHausdorffDim_zero :
    lowerMeasureHausdorffDim (0 : Measure X) = ⊤ := by simp [lowerMeasureHausdorffDim]

/-- The upper Hausdorff dimension of the zero measure is `0`. -/
@[simp, grind =] theorem upperMeasureHausdorffDim_zero :
    upperMeasureHausdorffDim (0 : Measure X) = 0 :=
  le_antisymm ((iInf_le_of_le (∅ : Set X) <| iInf_le_of_le MeasurableSet.empty <|
    iInf_le _ (by simp)).trans_eq dimH_empty) zero_le

/-- The zero measure has no exact Hausdorff dimension. -/
theorem not_hasMeasureHausdorffDim_zero (d : ℝ≥0∞) :
    ¬ HasMeasureHausdorffDim (0 : Measure X) d := by
  rintro ⟨h1, h2⟩; rw [lowerMeasureHausdorffDim_zero] at h1
  rw [upperMeasureHausdorffDim_zero] at h2; exact ENNReal.zero_ne_top (h2.trans h1.symm)

/-- Upper bound on `lowerMeasureHausdorffDim μ` from a measurable positive-measure set. -/
theorem lowerMeasureHausdorffDim_le_of_measurableSet_of_pos {μ : Measure X} {B : Set X}
    (hB : MeasurableSet B) (hμB : 0 < μ B) : lowerMeasureHausdorffDim μ ≤ dimH B :=
  iInf_le_of_le B <| iInf_le_of_le hB <| iInf_le _ hμB

/-- Upper bound on `upperMeasureHausdorffDim μ` from any full-measure set. -/
theorem upperMeasureHausdorffDim_le_of_compl_eq_zero {μ : Measure X} {B : Set X}
    (hBc : μ Bᶜ = 0) : upperMeasureHausdorffDim μ ≤ dimH B := by
  obtain ⟨C, hC, hCB, hCc⟩ := exists_measurableSet_subset_of_compl_eq_zero hBc
  exact (iInf_le_of_le C <| iInf_le_of_le hC <| iInf_le _ hCc).trans (dimH_mono hCB)

/-- `upperMeasureHausdorffDim` equals the infimum of `dimH B` over all sets with $\mu(B^c) = 0$. -/
theorem upperMeasureHausdorffDim_eq_iInf_set (μ : Measure X) :
    upperMeasureHausdorffDim μ = ⨅ (B : Set X) (_ : μ Bᶜ = 0), dimH B :=
  le_antisymm (le_iInf₂ fun _ hBc ↦ upperMeasureHausdorffDim_le_of_compl_eq_zero hBc)
    (le_iInf₂ fun B _ ↦ le_iInf fun hBc ↦ iInf₂_le B hBc)

/-- On a Borel space, `lowerMeasureHausdorffDim` equals the infimum over all sets of positive
measure. -/
theorem lowerMeasureHausdorffDim_eq_iInf_set [BorelSpace X] (μ : Measure X) :
    lowerMeasureHausdorffDim μ = ⨅ (B : Set X) (_ : 0 < μ B), dimH B := by
  refine le_antisymm (le_iInf₂ fun B hμB ↦ ?_) (le_iInf₂ fun B _ ↦ le_iInf fun hμB ↦ iInf₂_le B hμB)
  obtain ⟨G, hG, hBG, hdim⟩ := exists_measurableSet_superset_of_outer dimH
    (fun s : ℝ≥0 ↦ (μH[(s : ℝ)] : Measure X)) (fun _ _ h ↦ hausdorffMeasure_of_dimH_lt h)
    (fun _ _ h ↦ dimH_le_of_hausdorffMeasure_ne_top (by simp [h])) B
  exact (lowerMeasureHausdorffDim_le_of_measurableSet_of_pos hG
    (hμB.trans_le (measure_mono hBG))).trans hdim

/-- For any nonzero measure $\mu$, $\underline{\dim}_{\mathrm{H}}(\mu) \le
\overline{\dim}_{\mathrm{H}}(\mu)$. -/
theorem lowerMeasureHausdorffDim_le_upperMeasureHausdorffDim {μ : Measure X} (hμ : μ ≠ 0) :
    lowerMeasureHausdorffDim μ ≤ upperMeasureHausdorffDim μ :=
  le_iInf₂ fun _ hB ↦ le_iInf fun hBc ↦
    lowerMeasureHausdorffDim_le_of_measurableSet_of_pos hB (measure_pos_of_compl_eq_zero hμ hB hBc)

/-- `upperMeasureHausdorffDim μ ≤ dimH Set.univ`. -/
theorem upperMeasureHausdorffDim_le_dimH_univ (μ : Measure X) :
    upperMeasureHausdorffDim μ ≤ dimH (Set.univ : Set X) :=
  upperMeasureHausdorffDim_le_of_compl_eq_zero (by simp)

/-- For any probability measure $\mu$, `upperMeasureHausdorffDim μ = measureHausdorffDim μ`. -/
theorem upperMeasureHausdorffDim_eq_measureHausdorffDim (μ : Measure X)
    [IsProbabilityMeasure μ] : upperMeasureHausdorffDim μ = measureHausdorffDim μ :=
  iInf_congr fun _ ↦ iInf_congr fun hB ↦ iInf_congr_Prop (prob_compl_eq_zero_iff hB) fun _ ↦ rfl

/-- If a probability measure $\mu$ has exact Hausdorff dimension $d$, then
`measureHausdorffDim μ = d`. -/
theorem HasMeasureHausdorffDim.measureHausdorffDim_eq {μ : Measure X} [IsProbabilityMeasure μ]
    {d : ℝ≥0∞} (h : HasMeasureHausdorffDim μ d) : measureHausdorffDim μ = d :=
  (upperMeasureHausdorffDim_eq_measureHausdorffDim μ).symm.trans h.2

/-- Nonzero scalar multiplication leaves `lowerMeasureHausdorffDim` invariant. -/
theorem lowerMeasureHausdorffDim_smul (μ : Measure X) {c : ℝ≥0∞} (hc : c ≠ 0) :
    lowerMeasureHausdorffDim (c • μ) = lowerMeasureHausdorffDim μ :=
  iInf_congr fun _ ↦ iInf_congr fun _ ↦ iInf_congr_Prop
    (by simp [smul_eq_mul, pos_iff_ne_zero, hc]) fun _ ↦ rfl

/-- Nonzero scalar multiplication leaves `upperMeasureHausdorffDim` invariant. -/
theorem upperMeasureHausdorffDim_smul (μ : Measure X) {c : ℝ≥0∞} (hc : c ≠ 0) :
    upperMeasureHausdorffDim (c • μ) = upperMeasureHausdorffDim μ :=
  iInf_congr fun _ ↦ iInf_congr fun _ ↦ iInf_congr_Prop (by simp [smul_eq_mul, hc]) fun _ ↦ rfl

/-- If $\nu \ll \mu$, then $\underline{\dim}_{\mathrm{H}}(\mu) \le
\underline{\dim}_{\mathrm{H}}(\nu)$. -/
theorem lowerMeasureHausdorffDim_anti_of_absolutelyContinuous {μ ν : Measure X} (h : ν ≪ μ) :
    lowerMeasureHausdorffDim μ ≤ lowerMeasureHausdorffDim ν :=
  le_iInf₂ fun _ hB ↦ le_iInf fun hνB ↦ lowerMeasureHausdorffDim_le_of_measurableSet_of_pos hB <|
    pos_iff_ne_zero.mpr fun h0 ↦ hνB.ne' (h h0)

/-- If $\nu \ll \mu$, then $\overline{\dim}_{\mathrm{H}}(\nu) \le
\overline{\dim}_{\mathrm{H}}(\mu)$. -/
theorem upperMeasureHausdorffDim_mono_of_absolutelyContinuous {μ ν : Measure X} (h : ν ≪ μ) :
    upperMeasureHausdorffDim ν ≤ upperMeasureHausdorffDim μ :=
  le_iInf₂ fun _ _ ↦ le_iInf fun hBc ↦ upperMeasureHausdorffDim_le_of_compl_eq_zero (h hBc)

end HausdorffMeasureDimension

/-! ### Lower and Upper Packing Dimensions of Measures -/

section PackingMeasureDimension

variable {X : Type*} [PseudoMetricSpace X] [MeasurableSpace X]

/-- Lower packing dimension $\underline{\dim}_{\mathrm{P}}(\mu) :=
\inf\{\dim_{\mathrm{P}}(B) : B \text{ measurable},\; \mu(B) > 0\}$. Equals `⊤` when $\mu = 0$. -/
noncomputable def lowerMeasurePackingDim (μ : Measure X) : ℝ≥0∞ :=
  ⨅ (B : Set X) (_ : MeasurableSet B) (_ : 0 < μ B), Metric.packingDim B

/-- Definitional unfolding of `MeasureTheory.lowerMeasurePackingDim`. -/
theorem lowerMeasurePackingDim_def (μ : Measure X) :
    lowerMeasurePackingDim μ =
      ⨅ (B : Set X) (_ : MeasurableSet B) (_ : 0 < μ B), Metric.packingDim B := rfl

/-- Upper packing dimension $\overline{\dim}_{\mathrm{P}}(\mu) :=
\inf\{\dim_{\mathrm{P}}(B) : B \text{ measurable},\; \mu(B^c) = 0\}$. Equals `0` when $\mu = 0$. -/
noncomputable def upperMeasurePackingDim (μ : Measure X) : ℝ≥0∞ :=
  ⨅ (B : Set X) (_ : MeasurableSet B) (_ : μ Bᶜ = 0), Metric.packingDim B

/-- Definitional unfolding of `MeasureTheory.upperMeasurePackingDim`. -/
theorem upperMeasurePackingDim_def (μ : Measure X) :
    upperMeasurePackingDim μ =
      ⨅ (B : Set X) (_ : MeasurableSet B) (_ : μ Bᶜ = 0), Metric.packingDim B := rfl

/-- Exact packing dimensionality: $\underline{\dim}_{\mathrm{P}}(\mu) = d$ and
$\overline{\dim}_{\mathrm{P}}(\mu) = d$. -/
def HasMeasurePackingDim (μ : Measure X) (d : ℝ≥0∞) : Prop :=
  lowerMeasurePackingDim μ = d ∧ upperMeasurePackingDim μ = d

/-- Definitional unfolding of `MeasureTheory.HasMeasurePackingDim`. -/
theorem hasMeasurePackingDim_def (μ : Measure X) (d : ℝ≥0∞) :
    HasMeasurePackingDim μ d =
      (lowerMeasurePackingDim μ = d ∧ upperMeasurePackingDim μ = d) := rfl

/-- Characterization of `HasMeasurePackingDim` as matching lower and upper dimensions. -/
@[simp, grind =] theorem hasMeasurePackingDim_iff {μ : Measure X} {d : ℝ≥0∞} :
    HasMeasurePackingDim μ d ↔
      lowerMeasurePackingDim μ = d ∧ upperMeasurePackingDim μ = d := Iff.rfl

/-- The lower packing dimension of the zero measure is `⊤`. -/
@[simp, grind =] theorem lowerMeasurePackingDim_zero :
    lowerMeasurePackingDim (0 : Measure X) = ⊤ := by simp [lowerMeasurePackingDim]

/-- The upper packing dimension of the zero measure is `0`. -/
@[simp, grind =] theorem upperMeasurePackingDim_zero :
    upperMeasurePackingDim (0 : Measure X) = 0 :=
  le_antisymm ((iInf_le_of_le (∅ : Set X) <| iInf_le_of_le MeasurableSet.empty <|
    iInf_le _ (by simp)).trans_eq Metric.packingDim_empty) zero_le

/-- The zero measure has no exact packing dimension. -/
theorem not_hasMeasurePackingDim_zero (d : ℝ≥0∞) :
    ¬ HasMeasurePackingDim (0 : Measure X) d := by
  rintro ⟨h1, h2⟩; rw [lowerMeasurePackingDim_zero] at h1
  rw [upperMeasurePackingDim_zero] at h2; exact ENNReal.zero_ne_top (h2.trans h1.symm)

/-- Upper bound on `lowerMeasurePackingDim μ` from a measurable positive-measure set. -/
theorem lowerMeasurePackingDim_le_of_measurableSet_of_pos {μ : Measure X} {B : Set X}
    (hB : MeasurableSet B) (hμB : 0 < μ B) : lowerMeasurePackingDim μ ≤ Metric.packingDim B :=
  iInf_le_of_le B <| iInf_le_of_le hB <| iInf_le _ hμB

/-- Upper bound on `upperMeasurePackingDim μ` from any full-measure set. -/
theorem upperMeasurePackingDim_le_of_compl_eq_zero {μ : Measure X} {B : Set X}
    (hBc : μ Bᶜ = 0) : upperMeasurePackingDim μ ≤ Metric.packingDim B := by
  obtain ⟨C, hC, hCB, hCc⟩ := exists_measurableSet_subset_of_compl_eq_zero hBc
  exact (iInf_le_of_le C <| iInf_le_of_le hC <| iInf_le _ hCc).trans (Metric.packingDim_mono hCB)

/-- `upperMeasurePackingDim` equals the infimum of `packingDim B` over all sets with
$\mu(B^c) = 0$. -/
theorem upperMeasurePackingDim_eq_iInf_set (μ : Measure X) :
    upperMeasurePackingDim μ = ⨅ (B : Set X) (_ : μ Bᶜ = 0), Metric.packingDim B :=
  le_antisymm (le_iInf₂ fun _ hBc ↦ upperMeasurePackingDim_le_of_compl_eq_zero hBc)
    (le_iInf₂ fun B _ ↦ le_iInf fun hBc ↦ iInf₂_le B hBc)

/-- On a Borel space, `lowerMeasurePackingDim` equals the infimum over all sets of positive
measure. -/
theorem lowerMeasurePackingDim_eq_iInf_set [BorelSpace X] (μ : Measure X) :
    lowerMeasurePackingDim μ = ⨅ (B : Set X) (_ : 0 < μ B), Metric.packingDim B := by
  refine le_antisymm (le_iInf₂ fun B hμB ↦ ?_) (le_iInf₂ fun B _ ↦ le_iInf fun hμB ↦ iInf₂_le B hμB)
  obtain ⟨G, hG, hBG, hdim⟩ := exists_measurableSet_superset_of_outer Metric.packingDim
    (fun s : ℝ≥0 ↦ (packingMeasure (s : ℝ) : Measure X))
    (fun _ _ h ↦ by rw [packingMeasure_apply]; exact Metric.packingOuterMeasure_of_packingDim_lt h)
    (fun _ _ h ↦ Metric.packingDim_le_of_packingOuterMeasure_eq_zero
      (by rwa [← packingMeasure_apply])) B
  exact (lowerMeasurePackingDim_le_of_measurableSet_of_pos hG
    (hμB.trans_le (measure_mono hBG))).trans hdim

/-- For any nonzero measure $\mu$, $\underline{\dim}_{\mathrm{P}}(\mu) \le
\overline{\dim}_{\mathrm{P}}(\mu)$. -/
theorem lowerMeasurePackingDim_le_upperMeasurePackingDim {μ : Measure X} (hμ : μ ≠ 0) :
    lowerMeasurePackingDim μ ≤ upperMeasurePackingDim μ :=
  le_iInf₂ fun _ hB ↦ le_iInf fun hBc ↦
    lowerMeasurePackingDim_le_of_measurableSet_of_pos hB (measure_pos_of_compl_eq_zero hμ hB hBc)

/-- `upperMeasurePackingDim μ ≤ Metric.packingDim Set.univ`. -/
theorem upperMeasurePackingDim_le_packingDim_univ (μ : Measure X) :
    upperMeasurePackingDim μ ≤ Metric.packingDim (Set.univ : Set X) :=
  upperMeasurePackingDim_le_of_compl_eq_zero (by simp)

/-- Nonzero scalar multiplication leaves `lowerMeasurePackingDim` invariant. -/
theorem lowerMeasurePackingDim_smul (μ : Measure X) {c : ℝ≥0∞} (hc : c ≠ 0) :
    lowerMeasurePackingDim (c • μ) = lowerMeasurePackingDim μ :=
  iInf_congr fun _ ↦ iInf_congr fun _ ↦ iInf_congr_Prop
    (by simp [smul_eq_mul, pos_iff_ne_zero, hc]) fun _ ↦ rfl

/-- Nonzero scalar multiplication leaves `upperMeasurePackingDim` invariant. -/
theorem upperMeasurePackingDim_smul (μ : Measure X) {c : ℝ≥0∞} (hc : c ≠ 0) :
    upperMeasurePackingDim (c • μ) = upperMeasurePackingDim μ :=
  iInf_congr fun _ ↦ iInf_congr fun _ ↦ iInf_congr_Prop (by simp [smul_eq_mul, hc]) fun _ ↦ rfl

/-- If $\nu \ll \mu$, then $\underline{\dim}_{\mathrm{P}}(\mu) \le
\underline{\dim}_{\mathrm{P}}(\nu)$. -/
theorem lowerMeasurePackingDim_anti_of_absolutelyContinuous {μ ν : Measure X} (h : ν ≪ μ) :
    lowerMeasurePackingDim μ ≤ lowerMeasurePackingDim ν :=
  le_iInf₂ fun _ hB ↦ le_iInf fun hνB ↦ lowerMeasurePackingDim_le_of_measurableSet_of_pos hB <|
    pos_iff_ne_zero.mpr fun h0 ↦ hνB.ne' (h h0)

/-- If $\nu \ll \mu$, then $\overline{\dim}_{\mathrm{P}}(\nu) \le
\overline{\dim}_{\mathrm{P}}(\mu)$. -/
theorem upperMeasurePackingDim_mono_of_absolutelyContinuous {μ ν : Measure X} (h : ν ≪ μ) :
    upperMeasurePackingDim ν ≤ upperMeasurePackingDim μ :=
  le_iInf₂ fun _ _ ↦ le_iInf fun hBc ↦ upperMeasurePackingDim_le_of_compl_eq_zero (h hBc)

end PackingMeasureDimension

/-! ### Tricot Hierarchy Comparing Hausdorff and Packing Dimensions of Measures -/

section TricotHierarchy

variable {X : Type*} [MetricSpace X] [MeasurableSpace X]

/-- Tricot's inequality: $\underline{\dim}_{\mathrm{H}}(\mu) \le
\underline{\dim}_{\mathrm{P}}(\mu)$. -/
theorem lowerMeasureHausdorffDim_le_lowerMeasurePackingDim (μ : Measure X) :
    lowerMeasureHausdorffDim μ ≤ lowerMeasurePackingDim μ :=
  iInf_mono fun B ↦ iInf_mono fun _ ↦ iInf_mono fun _ ↦ Metric.dimH_le_packingDim B

/-- Tricot's inequality: $\overline{\dim}_{\mathrm{H}}(\mu) \le
\overline{\dim}_{\mathrm{P}}(\mu)$. -/
theorem upperMeasureHausdorffDim_le_upperMeasurePackingDim (μ : Measure X) :
    upperMeasureHausdorffDim μ ≤ upperMeasurePackingDim μ :=
  iInf_mono fun B ↦ iInf_mono fun _ ↦ iInf_mono fun _ ↦ Metric.dimH_le_packingDim B

/-- For any probability measure $\mu$, `measureHausdorffDim μ ≤ upperMeasurePackingDim μ`. -/
theorem measureHausdorffDim_le_upperMeasurePackingDim (μ : Measure X) [IsProbabilityMeasure μ] :
    measureHausdorffDim μ ≤ upperMeasurePackingDim μ :=
  (upperMeasureHausdorffDim_eq_measureHausdorffDim μ).symm.trans_le
    (upperMeasureHausdorffDim_le_upperMeasurePackingDim μ)

/-- If $\mu$ has exact Hausdorff dimension $d_1$ and exact packing dimension $d_2$, then
$d_1 \le d_2$. -/
theorem le_of_hasMeasureHausdorffDim_of_hasMeasurePackingDim {μ : Measure X} {d₁ d₂ : ℝ≥0∞}
    (hH : HasMeasureHausdorffDim μ d₁) (hP : HasMeasurePackingDim μ d₂) : d₁ ≤ d₂ :=
  hH.2 ▸ hP.2 ▸ upperMeasureHausdorffDim_le_upperMeasurePackingDim μ

/-- If $\mu$ has exact packing dimension $d$, then $\underline{\dim}_{\mathrm{H}}(\mu) \le d$. -/
theorem HasMeasurePackingDim.lowerMeasureHausdorffDim_le {μ : Measure X} {d : ℝ≥0∞}
    (h : HasMeasurePackingDim μ d) : lowerMeasureHausdorffDim μ ≤ d :=
  (lowerMeasureHausdorffDim_le_lowerMeasurePackingDim μ).trans_eq h.1

/-- If $\mu$ has exact packing dimension $d$, then $\overline{\dim}_{\mathrm{H}}(\mu) \le d$. -/
theorem HasMeasurePackingDim.upperMeasureHausdorffDim_le {μ : Measure X} {d : ℝ≥0∞}
    (h : HasMeasurePackingDim μ d) : upperMeasureHausdorffDim μ ≤ d :=
  (upperMeasureHausdorffDim_le_upperMeasurePackingDim μ).trans_eq h.2

/-- If a probability measure $\mu$ has exact packing dimension $d$, then
`measureHausdorffDim μ ≤ d`. -/
theorem HasMeasurePackingDim.measureHausdorffDim_le {μ : Measure X} [IsProbabilityMeasure μ]
    {d : ℝ≥0∞} (h : HasMeasurePackingDim μ d) : measureHausdorffDim μ ≤ d :=
  (measureHausdorffDim_le_upperMeasurePackingDim μ).trans_eq h.2

end TricotHierarchy

/-! ### Bi-Lipschitz Pushforward and Equivalent-Metric Invariance -/

section MetricInvariance

private lemma lower_map_eq_aux {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    {dX : Set X → ℝ≥0∞} {dY : Set Y → ℝ≥0∞} {f : X → Y} (hfe : MeasurableEmbedding f)
    (himg : ∀ A : Set X, dY (f '' A) ≤ dX A) (hpre : ∀ B : Set Y, dX (f ⁻¹' B) ≤ dY B)
    (μ : Measure X) :
    (⨅ (B : Set Y) (_ : MeasurableSet B) (_ : 0 < (μ.map f) B), dY B) =
      ⨅ (A : Set X) (_ : MeasurableSet A) (_ : 0 < μ A), dX A :=
  le_antisymm
    (le_iInf₂ fun A hA ↦ le_iInf fun hpos ↦ by
      have hm := hfe.measurableSet_image.mpr hA
      exact (iInf_le_of_le (f '' A) <| iInf_le_of_le hm <| iInf_le _
        (by rwa [Measure.map_apply hfe.measurable hm, hfe.injective.preimage_image])).trans
        (himg A))
    (le_iInf₂ fun B hB ↦ le_iInf fun hpos ↦ by
      rw [Measure.map_apply hfe.measurable hB] at hpos
      exact (iInf_le_of_le (f ⁻¹' B) <| iInf_le_of_le (hfe.measurable hB) <|
        iInf_le _ hpos).trans (hpre B))

private lemma upper_map_eq_aux {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    {dX : Set X → ℝ≥0∞} {dY : Set Y → ℝ≥0∞} {f : X → Y} (hfe : MeasurableEmbedding f)
    (himg : ∀ A : Set X, dY (f '' A) ≤ dX A) (hpre : ∀ B : Set Y, dX (f ⁻¹' B) ≤ dY B)
    (μ : Measure X) :
    (⨅ (B : Set Y) (_ : MeasurableSet B) (_ : (μ.map f) Bᶜ = 0), dY B) =
      ⨅ (A : Set X) (_ : MeasurableSet A) (_ : μ Aᶜ = 0), dX A :=
  le_antisymm
    (le_iInf₂ fun A hA ↦ le_iInf fun hAc ↦ by
      have hm := hfe.measurableSet_image.mpr hA
      have hAc' : (μ.map f) (f '' A)ᶜ = 0 := by
        rw [Measure.map_apply hfe.measurable hm.compl, preimage_compl, hfe.injective.preimage_image]
        exact hAc
      exact (iInf_le_of_le (f '' A) <| iInf_le_of_le hm <| iInf_le _ hAc').trans (himg A))
    (le_iInf₂ fun B hB ↦ le_iInf fun hBc ↦ by
      rw [Measure.map_apply hfe.measurable hB.compl] at hBc
      exact (iInf_le_of_le (f ⁻¹' B) <| iInf_le_of_le (hfe.measurable hB) <|
        iInf_le _ (by simpa using hBc)).trans (hpre B))

section MapInvariance

/-- Bi-Lipschitz measurable-embedding invariance of `lowerMeasureHausdorffDim`. -/
theorem lowerMeasureHausdorffDim_map_of_biLipschitz {X Y : Type*} [EMetricSpace X] [EMetricSpace Y]
    [MeasurableSpace X] [MeasurableSpace Y] {K₁ K₂ : ℝ≥0} {f : X → Y}
    (hanti : AntilipschitzWith K₁ f) (hlip : LipschitzWith K₂ f)
    (hfe : MeasurableEmbedding f) (μ : Measure X) :
    lowerMeasureHausdorffDim (μ.map f) = lowerMeasureHausdorffDim μ :=
  lower_map_eq_aux hfe hlip.dimH_image_le hanti.dimH_preimage_le μ

/-- Bi-Lipschitz measurable-embedding invariance of `upperMeasureHausdorffDim`. -/
theorem upperMeasureHausdorffDim_map_of_biLipschitz {X Y : Type*} [EMetricSpace X] [EMetricSpace Y]
    [MeasurableSpace X] [MeasurableSpace Y] {K₁ K₂ : ℝ≥0} {f : X → Y}
    (hanti : AntilipschitzWith K₁ f) (hlip : LipschitzWith K₂ f)
    (hfe : MeasurableEmbedding f) (μ : Measure X) :
    upperMeasureHausdorffDim (μ.map f) = upperMeasureHausdorffDim μ :=
  upper_map_eq_aux hfe hlip.dimH_image_le hanti.dimH_preimage_le μ

/-- Bi-Lipschitz measurable-embedding invariance of `HasMeasureHausdorffDim`. -/
theorem hasMeasureHausdorffDim_map_iff_of_biLipschitz {X Y : Type*} [EMetricSpace X]
    [EMetricSpace Y] [MeasurableSpace X] [MeasurableSpace Y] {K₁ K₂ : ℝ≥0} {f : X → Y}
    (hanti : AntilipschitzWith K₁ f) (hlip : LipschitzWith K₂ f)
    (hfe : MeasurableEmbedding f) (μ : Measure X) (d : ℝ≥0∞) :
    HasMeasureHausdorffDim (μ.map f) d ↔ HasMeasureHausdorffDim μ d := by
  simp [lowerMeasureHausdorffDim_map_of_biLipschitz hanti hlip hfe μ,
    upperMeasureHausdorffDim_map_of_biLipschitz hanti hlip hfe μ]

/-- Bi-Lipschitz measurable-embedding invariance of `lowerMeasurePackingDim`. -/
theorem lowerMeasurePackingDim_map_of_biLipschitz {X Y : Type*} [PseudoMetricSpace X]
    [PseudoMetricSpace Y] [MeasurableSpace X] [MeasurableSpace Y] {K₁ K₂ : ℝ≥0} {f : X → Y}
    (hanti : AntilipschitzWith K₁ f) (hlip : LipschitzWith K₂ f)
    (hfe : MeasurableEmbedding f) (μ : Measure X) :
    lowerMeasurePackingDim (μ.map f) = lowerMeasurePackingDim μ :=
  lower_map_eq_aux hfe hlip.packingDim_image_le (fun B ↦
    (hanti.antilipschitzOnWith (s := f ⁻¹' B)).packingDim_le_image.trans
      (Metric.packingDim_mono (image_preimage_subset f B))) μ

/-- Bi-Lipschitz measurable-embedding invariance of `upperMeasurePackingDim`. -/
theorem upperMeasurePackingDim_map_of_biLipschitz {X Y : Type*} [PseudoMetricSpace X]
    [PseudoMetricSpace Y] [MeasurableSpace X] [MeasurableSpace Y] {K₁ K₂ : ℝ≥0} {f : X → Y}
    (hanti : AntilipschitzWith K₁ f) (hlip : LipschitzWith K₂ f)
    (hfe : MeasurableEmbedding f) (μ : Measure X) :
    upperMeasurePackingDim (μ.map f) = upperMeasurePackingDim μ :=
  upper_map_eq_aux hfe hlip.packingDim_image_le (fun B ↦
    (hanti.antilipschitzOnWith (s := f ⁻¹' B)).packingDim_le_image.trans
      (Metric.packingDim_mono (image_preimage_subset f B))) μ

/-- Bi-Lipschitz measurable-embedding invariance of `HasMeasurePackingDim`. -/
theorem hasMeasurePackingDim_map_iff_of_biLipschitz {X Y : Type*} [PseudoMetricSpace X]
    [PseudoMetricSpace Y] [MeasurableSpace X] [MeasurableSpace Y] {K₁ K₂ : ℝ≥0} {f : X → Y}
    (hanti : AntilipschitzWith K₁ f) (hlip : LipschitzWith K₂ f)
    (hfe : MeasurableEmbedding f) (μ : Measure X) (d : ℝ≥0∞) :
    HasMeasurePackingDim (μ.map f) d ↔ HasMeasurePackingDim μ d := by
  simp [lowerMeasurePackingDim_map_of_biLipschitz hanti hlip hfe μ,
    upperMeasurePackingDim_map_of_biLipschitz hanti hlip hfe μ]

end MapInvariance

section EquivMetric

private lemma id_lipschitz_of_equiv {X : Type*} (m₁ m₂ : PseudoMetricSpace X) {C : ℝ} (hC : 0 < C)
    (hlo : ∀ x y : X, C⁻¹ * @dist X m₁.toDist x y ≤ @dist X m₂.toDist x y)
    (hhi : ∀ x y : X, @dist X m₂.toDist x y ≤ C * @dist X m₁.toDist x y) :
    @LipschitzWith X X m₁.toPseudoEMetricSpace m₂.toPseudoEMetricSpace ⟨C, hC.le⟩ id ∧
      @LipschitzWith X X m₂.toPseudoEMetricSpace m₁.toPseudoEMetricSpace ⟨C, hC.le⟩ id :=
  ⟨@LipschitzWith.of_dist_le_mul X X m₁ m₂ ⟨C, hC.le⟩ id hhi,
   @LipschitzWith.of_dist_le_mul X X m₂ m₁ ⟨C, hC.le⟩ id fun x y ↦ by
     have h := mul_le_mul_of_nonneg_left (hlo x y) hC.le
     rwa [← mul_assoc, mul_inv_cancel₀ hC.ne', one_mul] at h⟩

private lemma dimH_eq_of_equiv_metric {X : Type*} (m₁ m₂ : MetricSpace X) {C : ℝ} (hC : 0 < C)
    (hlo : ∀ x y : X, C⁻¹ * @dist X m₁.toDist x y ≤ @dist X m₂.toDist x y)
    (hhi : ∀ x y : X, @dist X m₂.toDist x y ≤ C * @dist X m₁.toDist x y) (B : Set X) :
    @dimH X m₂.toEMetricSpace B = @dimH X m₁.toEMetricSpace B := by
  obtain ⟨h12, h21⟩ := id_lipschitz_of_equiv m₁.toPseudoMetricSpace m₂.toPseudoMetricSpace hC
    hlo hhi
  exact le_antisymm
    (by simpa only [image_id] using
      @LipschitzWith.dimH_image_le X X m₁.toEMetricSpace m₂.toEMetricSpace _ id h12 B)
    (by simpa only [image_id] using
      @LipschitzWith.dimH_image_le X X m₂.toEMetricSpace m₁.toEMetricSpace _ id h21 B)

private lemma packingDim_eq_of_equiv_metric {X : Type*} (m₁ m₂ : PseudoMetricSpace X) {C : ℝ}
    (hC : 0 < C) (hlo : ∀ x y : X, C⁻¹ * @dist X m₁.toDist x y ≤ @dist X m₂.toDist x y)
    (hhi : ∀ x y : X, @dist X m₂.toDist x y ≤ C * @dist X m₁.toDist x y) (B : Set X) :
    @Metric.packingDim X m₂ B = @Metric.packingDim X m₁ B := by
  obtain ⟨h12, h21⟩ := id_lipschitz_of_equiv m₁ m₂ hC hlo hhi
  exact le_antisymm
    (by simpa only [image_id] using @LipschitzWith.packingDim_image_le X X m₁ m₂ _ id h12 B)
    (by simpa only [image_id] using @LipschitzWith.packingDim_image_le X X m₂ m₁ _ id h21 B)

/-- Bi-Lipschitz equivalent metrics define the same `lowerMeasureHausdorffDim`. -/
theorem lowerMeasureHausdorffDim_eq_of_equiv_metric {X : Type*} [MeasurableSpace X]
    (m₁ m₂ : MetricSpace X) (μ : Measure X) {C : ℝ} (hC : 0 < C)
    (hlo : ∀ x y : X, C⁻¹ * @dist X m₁.toDist x y ≤ @dist X m₂.toDist x y)
    (hhi : ∀ x y : X, @dist X m₂.toDist x y ≤ C * @dist X m₁.toDist x y) :
    @lowerMeasureHausdorffDim X m₂.toEMetricSpace _ μ =
      @lowerMeasureHausdorffDim X m₁.toEMetricSpace _ μ := by
  simp_rw [@lowerMeasureHausdorffDim_def X m₂.toEMetricSpace _,
    @lowerMeasureHausdorffDim_def X m₁.toEMetricSpace _,
    dimH_eq_of_equiv_metric m₁ m₂ hC hlo hhi]

/-- Bi-Lipschitz equivalent metrics define the same `upperMeasureHausdorffDim`. -/
theorem upperMeasureHausdorffDim_eq_of_equiv_metric {X : Type*} [MeasurableSpace X]
    (m₁ m₂ : MetricSpace X) (μ : Measure X) {C : ℝ} (hC : 0 < C)
    (hlo : ∀ x y : X, C⁻¹ * @dist X m₁.toDist x y ≤ @dist X m₂.toDist x y)
    (hhi : ∀ x y : X, @dist X m₂.toDist x y ≤ C * @dist X m₁.toDist x y) :
    @upperMeasureHausdorffDim X m₂.toEMetricSpace _ μ =
      @upperMeasureHausdorffDim X m₁.toEMetricSpace _ μ := by
  simp_rw [@upperMeasureHausdorffDim_def X m₂.toEMetricSpace _,
    @upperMeasureHausdorffDim_def X m₁.toEMetricSpace _,
    dimH_eq_of_equiv_metric m₁ m₂ hC hlo hhi]

/-- Bi-Lipschitz equivalent metrics preserve `HasMeasureHausdorffDim`. -/
theorem hasMeasureHausdorffDim_iff_of_equiv_metric {X : Type*} [MeasurableSpace X]
    (m₁ m₂ : MetricSpace X) (μ : Measure X) {C : ℝ} (hC : 0 < C)
    (hlo : ∀ x y : X, C⁻¹ * @dist X m₁.toDist x y ≤ @dist X m₂.toDist x y)
    (hhi : ∀ x y : X, @dist X m₂.toDist x y ≤ C * @dist X m₁.toDist x y) (d : ℝ≥0∞) :
    @HasMeasureHausdorffDim X m₂.toEMetricSpace _ μ d ↔
      @HasMeasureHausdorffDim X m₁.toEMetricSpace _ μ d := by
  rw [@hasMeasureHausdorffDim_iff X m₂.toEMetricSpace _,
    @hasMeasureHausdorffDim_iff X m₁.toEMetricSpace _,
    lowerMeasureHausdorffDim_eq_of_equiv_metric m₁ m₂ μ hC hlo hhi,
    upperMeasureHausdorffDim_eq_of_equiv_metric m₁ m₂ μ hC hlo hhi]

/-- Bi-Lipschitz equivalent pseudometrics define the same `lowerMeasurePackingDim`. -/
theorem lowerMeasurePackingDim_eq_of_equiv_metric {X : Type*} [MeasurableSpace X]
    (m₁ m₂ : PseudoMetricSpace X) (μ : Measure X) {C : ℝ} (hC : 0 < C)
    (hlo : ∀ x y : X, C⁻¹ * @dist X m₁.toDist x y ≤ @dist X m₂.toDist x y)
    (hhi : ∀ x y : X, @dist X m₂.toDist x y ≤ C * @dist X m₁.toDist x y) :
    @lowerMeasurePackingDim X m₂ _ μ = @lowerMeasurePackingDim X m₁ _ μ := by
  simp_rw [@lowerMeasurePackingDim_def X m₂ _, @lowerMeasurePackingDim_def X m₁ _,
    packingDim_eq_of_equiv_metric m₁ m₂ hC hlo hhi]

/-- Bi-Lipschitz equivalent pseudometrics define the same `upperMeasurePackingDim`. -/
theorem upperMeasurePackingDim_eq_of_equiv_metric {X : Type*} [MeasurableSpace X]
    (m₁ m₂ : PseudoMetricSpace X) (μ : Measure X) {C : ℝ} (hC : 0 < C)
    (hlo : ∀ x y : X, C⁻¹ * @dist X m₁.toDist x y ≤ @dist X m₂.toDist x y)
    (hhi : ∀ x y : X, @dist X m₂.toDist x y ≤ C * @dist X m₁.toDist x y) :
    @upperMeasurePackingDim X m₂ _ μ = @upperMeasurePackingDim X m₁ _ μ := by
  simp_rw [@upperMeasurePackingDim_def X m₂ _, @upperMeasurePackingDim_def X m₁ _,
    packingDim_eq_of_equiv_metric m₁ m₂ hC hlo hhi]

/-- Bi-Lipschitz equivalent pseudometrics preserve `HasMeasurePackingDim`. -/
theorem hasMeasurePackingDim_iff_of_equiv_metric {X : Type*} [MeasurableSpace X]
    (m₁ m₂ : PseudoMetricSpace X) (μ : Measure X) {C : ℝ} (hC : 0 < C)
    (hlo : ∀ x y : X, C⁻¹ * @dist X m₁.toDist x y ≤ @dist X m₂.toDist x y)
    (hhi : ∀ x y : X, @dist X m₂.toDist x y ≤ C * @dist X m₁.toDist x y) (d : ℝ≥0∞) :
    @HasMeasurePackingDim X m₂ _ μ d ↔ @HasMeasurePackingDim X m₁ _ μ d := by
  rw [@hasMeasurePackingDim_iff X m₂ _, @hasMeasurePackingDim_iff X m₁ _,
    lowerMeasurePackingDim_eq_of_equiv_metric m₁ m₂ μ hC hlo hhi,
    upperMeasurePackingDim_eq_of_equiv_metric m₁ m₂ μ hC hlo hhi]

end EquivMetric

end MetricInvariance

/-! ### Rogers–Taylor–Tricot / Cutler / Frostman Density-Comparison Theorems -/

section SetDensityComparison

/-- **Packing dimension upper bound (Rogers–Taylor–Tricot)**: for any finite measure $\mu$ on a
pseudometric space with measurable open sets (no separability required), if
$\overline{d}_\mu(x) \le s$ ($s \ge 0$) for all $x \in E$, then $\dim_{\mathrm{P}}(E) \le s$. -/
theorem packingDim_le_of_forall_upperPointwiseDim_le {X : Type*} [PseudoMetricSpace X]
    [MeasurableSpace X] [OpensMeasurableSpace X] {μ : Measure X} [IsFiniteMeasure μ]
    {s : ℝ} (hs : 0 ≤ s) {E : Set X}
    (h : ∀ x ∈ E, upperPointwiseDim μ x ≤ ENNReal.ofReal s) :
    Metric.packingDim E ≤ ENNReal.ofReal s := by
  refine le_ofReal_of_forall_gt hs fun t hst ↦ ?_
  have ht_pos : 0 < t := hs.trans_lt hst; let tnn : ℝ≥0 := ⟨t, ht_pos.le⟩
  let Em : ℕ → Set X := fun m ↦
    {x ∈ E | ∀ r : ℝ, 0 < r → r ≤ 1 / ((m : ℝ) + 1) →
      ENNReal.ofReal (r ^ t) ≤ μ (Metric.ball x r)}
  have hcov : E ⊆ ⋃ m : ℕ, Em m := fun x hx ↦
    let ⟨m, hm⟩ := exists_nat_of_eventually_nhdsGT_zero
      ((upperPointwiseDim_le_ofReal_iff hs).mp (h x hx) t hst)
    mem_iUnion.mpr ⟨m, hx, hm⟩
  refine (Metric.packingDim_mono hcov).trans ?_
  rw [Metric.packingDim_iUnion, show ENNReal.ofReal t = (tnn : ℝ≥0∞) from
    ENNReal.ofReal_coe_nnreal (p := tnn)]
  refine iSup_le fun m ↦ Metric.packingDim_le_of_packingOuterMeasure_ne_top ?_
  let δm : ℝ := 1 / ((m : ℝ) + 1)
  have hbound : packingPreMeasureAux t δm (Em m) ≤ ENNReal.ofReal (2 ^ t) * μ Set.univ := by
    refine packingPreMeasureAux_le fun n x r hp ↦ ?_
    have hsum : (∑ i : Fin n, ENNReal.ofReal (2 * r i) ^ t) ≤
        ENNReal.ofReal (2 ^ t) * ∑ i : Fin n, μ (Metric.ball (x i) (r i)) := by
      rw [Finset.mul_sum]; refine Finset.sum_le_sum fun i _ ↦ ?_
      rw [ofReal_mul_rpow_eq zero_lt_two (hp.radius_pos i)]
      exact mul_right_mono ((hp.center_mem i).2 (r i) (hp.radius_pos i) (hp.radius_le i))
    have hdisj : Set.PairwiseDisjoint (Finset.univ : Finset (Fin n))
        (fun i ↦ Metric.ball (x i) (r i)) := fun i _ j _ hij ↦
      (hp.pairwise_disjoint hij).mono ball_subset_closedBall ball_subset_closedBall
    have hmeas : (∑ i : Fin n, μ (Metric.ball (x i) (r i))) ≤ μ Set.univ := by
      rw [← measure_biUnion_finset hdisj (fun _ _ ↦ Metric.isOpen_ball.measurableSet)]
      exact measure_mono (subset_univ _)
    exact hsum.trans (mul_right_mono hmeas)
  exact ((packingOuterMeasure_le_packingPreMeasure t (Em m)).trans
    ((packingPreMeasure_le_packingPreMeasureAux (by positivity : 0 < δm) (Em m)).trans hbound)
    |>.trans_lt (ENNReal.mul_lt_top ENNReal.ofReal_lt_top (measure_lt_top μ Set.univ))).ne

private lemma packingPreMeasure_eq_top_of_forall_le_upperPointwiseDim {X : Type*}
    [PseudoMetricSpace X] [SeparableSpace X] [MeasurableSpace X] {μ : Measure X}
    [IsLocallyFiniteMeasure μ] {s t : ℝ} (hts : t < s) {F : Set X}
    (hμF : 0 < μ F) (h : ∀ x ∈ F, ENNReal.ofReal s ≤ upperPointwiseDim μ x) :
    packingPreMeasure t F = ⊤ := by
  classical
  obtain ⟨u, htu, hus⟩ := exists_between hts; have hut_pos : 0 < u - t := sub_pos.mpr htu
  refine eq_top_iff.mpr (le_packingPreMeasure_iff.mpr fun δ hδ ↦ ?_)
  by_contra hlt_top
  have hne_top : packingPreMeasureAux t δ F ≠ ⊤ := fun htop ↦ hlt_top (htop ▸ le_rfl)
  have hstep : ∀ η : ℝ, 0 < η → η ≤ δ →
      μ F ≤ ENNReal.ofReal (3 ^ u * (2 * η) ^ (u - t)) * packingPreMeasureAux t δ F := by
    intro η hη_pos hη_le
    have hex_r : ∀ a : F, ∃ R : ℝ, 0 < R ∧ R < 6 * η ∧
        μ (Metric.ball a.val R) ≤ ENNReal.ofReal (R ^ u) := fun a ↦ by
      have hfreq := (ofReal_le_upperPointwiseDim_iff
        (exists_fin_ball_of_locallyFinite μ a.val) s).mp (h a.val a.property) u hus
      obtain ⟨R, hR_m, hR⟩ :=
        (hfreq.and_eventually (Ioo_mem_nhdsGT (by linarith : 0 < 6 * η))).exists
      exact ⟨R, hR.1, hR.2, hR_m⟩
    choose R hR_pos hR_lt hR_meas using hex_r
    let r : F → ℝ := fun a ↦ R a / 6
    have hr_pos : ∀ a : F, 0 < r a := fun a ↦ div_pos (hR_pos a) (by norm_num)
    have hr_le : ∀ a : F, r a ≤ η := fun a ↦ by dsimp [r]; linarith [hR_lt a]
    obtain ⟨U, _, hU_disj, hU_cov⟩ :=
      Vitali.exists_disjoint_subfamily_covering_enlargement_closedBall
        (Set.univ : Set F) (fun a : F ↦ a.val) r η (fun a _ ↦ hr_le a) 5 (by norm_num)
    have hU_cnt : U.Countable := hU_disj.countable_of_nonempty_interior fun a _ ↦
      ⟨a.val, interior_maximal ball_subset_closedBall Metric.isOpen_ball (mem_ball_self (hr_pos a))⟩
    have : Countable U := hU_cnt.to_subtype
    have hF_sub : F ⊆ ⋃ b : U, Metric.closedBall b.val.val (5 * r b.val) := fun x hx ↦
      let ⟨b, hbU, hsub⟩ := hU_cov ⟨x, hx⟩ trivial
      mem_iUnion.mpr ⟨⟨b, hbU⟩, hsub (mem_closedBall_self (hr_pos ⟨x, hx⟩).le)⟩
    have hball_bound : ∀ b : U, μ (Metric.closedBall b.val.val (5 * r b.val)) ≤
        ENNReal.ofReal (3 ^ u * (2 * η) ^ (u - t)) * ENNReal.ofReal (2 * r b.val) ^ t := fun b ↦ by
      refine (measure_mono (closedBall_subset_ball (by dsimp [r]; linarith [hR_pos b.val]))).trans
        ((hR_meas b.val).trans ?_)
      have h2r_pos : 0 < 2 * r b.val := by linarith [hr_pos b.val]
      rw [show R b.val =
          3 * (2 * r b.val) by dsimp [r]; ring, Real.mul_rpow (by norm_num) h2r_pos.le,
        show (2 * r b.val) ^ u = (2 * r b.val) ^ (u - t) * (2 * r b.val) ^ t by
          rw [← Real.rpow_add h2r_pos, sub_add_cancel],
        ← mul_assoc, ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_rpow_of_pos h2r_pos]
      exact mul_left_mono (ENNReal.ofReal_le_ofReal <| mul_le_mul_of_nonneg_left
        (Real.rpow_le_rpow h2r_pos.le (by linarith [hr_le b.val]) hut_pos.le) (by positivity))
    have htsum_le : (∑' b : U, ENNReal.ofReal (2 * r b.val) ^ t) ≤ packingPreMeasureAux t δ F := by
      rw [tsum_eq_iSup_sum]; refine iSup_le fun S ↦ ?_
      let e : Fin S.card ≃ S := (Finset.equivFin S).symm
      have hp : Metric.IsClosedBallPacking δ F (fun i ↦ (e i).val.val.val) (fun i ↦ r
          (e i).val.val) :=
        ⟨fun i ↦ (e i).val.val.property, fun i ↦ ⟨hr_pos _, (hr_le _).trans hη_le⟩, fun i j hij ↦
          hU_disj (e i).val.property (e j).val.property (fun heq ↦ hij (e.injective (Subtype.ext
              (Subtype.ext heq))))⟩
      have hsum_eq : (∑ b ∈ S, ENNReal.ofReal (2 * r b.val) ^ t) =
          ∑ i : Fin S.card, ENNReal.ofReal (2 * r (e i).val.val) ^ t := by
        rw [← Finset.sum_coe_sort S]
        exact (e.sum_comp fun b : S ↦ ENNReal.ofReal (2 * r b.val.val) ^ t).symm
      exact hsum_eq ▸ le_packingPreMeasureAux_of_isClosedBallPacking hp
    calc μ F ≤ ∑' b : U, μ (Metric.closedBall b.val.val (5 * r b.val)) :=
          (measure_mono hF_sub).trans (measure_iUnion_le _)
      _ ≤ ∑' b : U, ENNReal.ofReal (3 ^ u * (2 * η) ^ (u - t)) * ENNReal.ofReal (2 * r b.val) ^ t :=
          tsum_le_tsum hball_bound
      _ = ENNReal.ofReal (3 ^ u * (2 * η) ^ (u - t)) * ∑' b : U, ENNReal.ofReal (2 * r b.val) ^ t :=
          ENNReal.tsum_mul_left
      _ ≤ ENNReal.ofReal (3 ^ u * (2 * η) ^ (u - t)) * packingPreMeasureAux t δ F :=
          mul_right_mono htsum_le
  have htend0 : Tendsto (fun η : ℝ ↦
      ENNReal.ofReal (3 ^ u * (2 * η) ^ (u - t)) * packingPreMeasureAux t δ F)
      (𝓝[>] 0) (𝓝 0) := by
    have h2 : Tendsto (fun η : ℝ ↦ 2 * η) (𝓝[>] 0) (𝓝 0) := by
      simpa using ((continuous_const_mul (2 : ℝ)).tendsto 0).mono_left nhdsWithin_le_nhds
    have hpow : Tendsto (fun η : ℝ ↦ (2 * η) ^ (u - t)) (𝓝[>] 0) (𝓝 0) := by
      simpa only [Function.comp_def, Real.zero_rpow hut_pos.ne'] using
        ((Real.continuous_rpow_const hut_pos.le).tendsto 0).comp h2
    have hof : Tendsto (fun η : ℝ ↦ ENNReal.ofReal (3 ^ u * (2 * η) ^ (u - t)))
        (𝓝[>] 0) (𝓝 0) := by
      simpa only [Function.comp_def, ENNReal.ofReal_zero] using
        (ENNReal.continuous_ofReal.tendsto 0).comp (by simpa using hpow.const_mul (3 ^ u))
    simpa using ENNReal.Tendsto.mul_const hof (Or.inr hne_top)
  exact hμF.ne' (nonpos_iff_eq_zero.mp (ge_of_tendsto htend0
    (Filter.mem_of_superset (Ioo_mem_nhdsGT hδ) fun η hη ↦ hstep η hη.1 hη.2.le)))

/-- **Packing dimension lower bound (Rogers–Taylor–Tricot)**: for any locally finite measure $\mu$
on a separable pseudometric space, if $0 < \mu(E)$ and $s \le \overline{d}_\mu(x)$ for all
$x \in E$, then $\mathrm{ofReal}(s) \le \dim_{\mathrm{P}}(E)$. -/
theorem ofReal_le_packingDim_of_forall_le_upperPointwiseDim {X : Type*} [PseudoMetricSpace X]
    [SeparableSpace X] [MeasurableSpace X] {μ : Measure X} [IsLocallyFiniteMeasure μ]
    {s : ℝ} {E : Set X} (hμE : 0 < μ E)
    (h : ∀ x ∈ E, ENNReal.ofReal s ≤ upperPointwiseDim μ x) :
    ENNReal.ofReal s ≤ Metric.packingDim E := by
  refine ofReal_le_of_forall_pos_lt fun t ht0 hts ↦ ?_
  let tnn : ℝ≥0 := ⟨t, ht0.le⟩
  rw [show ENNReal.ofReal t = (tnn : ℝ≥0∞) from ENNReal.ofReal_coe_nnreal (p := tnn)]
  refine Metric.le_packingDim_of_packingOuterMeasure_ne_zero ?_
  have htop : packingOuterMeasure t E = ⊤ := by
    rw [packingOuterMeasure_apply, eq_top_iff]; refine le_iInf₂ fun u hu ↦ ?_
    obtain ⟨n, hn_pos⟩ := exists_pos_measure_inter_of_subset_iUnion hμE hu
    have hpre_top : packingPreMeasure t (E ∩ u n) = ⊤ :=
      packingPreMeasure_eq_top_of_forall_le_upperPointwiseDim hts hn_pos fun x hx ↦ h x hx.1
    exact hpre_top.symm.trans_le ((packingPreMeasure_mono inter_subset_right).trans
      (le_tsum (fun k ↦ packingPreMeasure t (u k)) n))
  exact htop ▸ ENNReal.top_ne_zero

private lemma le_dimH_of_mass_bound {X : Type*} [MetricSpace X] {t ρ : ℝ} (ht0 : 0 < t)
    (hρ_pos : 0 < ρ) {F : Set X} {m : Set X → ℝ≥0∞}
    (hm_empty : m ∅ = 0) (hm_mono : Monotone m)
    (hm_iUnion : ∀ s : ℕ → Set X, m (⋃ n, s n) ≤ ∑' n, m (s n)) (hmF : 0 < m F)
    (hball : ∀ x ∈ F, ∀ r : ℝ, 0 < r → r ≤ ρ → m (Metric.ball x r) ≤ ENNReal.ofReal (r ^ t)) :
    ENNReal.ofReal t ≤ dimH F := by
  borelize X; let tnn : ℝ≥0 := ⟨t, ht0.le⟩
  have h2t_pos : 0 < ENNReal.ofReal (2 ^ t) := ENNReal.ofReal_pos.mpr (by positivity)
  have hδ_pos : 0 < ENNReal.ofReal (ρ / 2) := ENNReal.ofReal_pos.mpr (half_pos hρ_pos)
  have hm_le_H : m F ≤ ENNReal.ofReal (2 ^ t) * μH[t] F := by
    rw [mul_comm, ← ENNReal.div_le_iff_le_mul (Or.inl h2t_pos.ne') (Or.inl ENNReal.ofReal_ne_top),
      Measure.hausdorffMeasure_apply]
    refine le_trans ?_ (le_iSup₂ (ENNReal.ofReal (ρ / 2)) hδ_pos)
    refine le_iInf₂ fun A hFA ↦ le_iInf fun hdiam ↦ ?_
    rw [ENNReal.div_le_iff_le_mul (Or.inl h2t_pos.ne') (Or.inl ENNReal.ofReal_ne_top), mul_comm]
    have hpiece : ∀ n, m (F ∩ A n) ≤
        ENNReal.ofReal (2 ^ t) * ⨆ _ : (A n).Nonempty, Metric.ediam (A n) ^ t := fun n ↦ by
      rcases (F ∩ A n).eq_empty_or_nonempty with hemp | ⟨x, hxF, hxA⟩
      · rw [hemp, hm_empty]; exact zero_le
      have hne : (A n).Nonempty := ⟨x, hxA⟩; simp only [hne, iSup_pos]
      have hed_ne_top : Metric.ediam (A n) ≠ ⊤ := ((hdiam n).trans_lt ENNReal.ofReal_lt_top).ne
      rcases eq_or_lt_of_le (zero_le (a := Metric.ediam (A n))) with hd0 | hd_pos
      · have hsub_sing : F ∩ A n ⊆ {x} := fun z ⟨_, hzA⟩ ↦ mem_singleton_iff.mpr <|
          edist_eq_zero.mp (le_antisymm ((edist_le_ediam_of_mem hzA hxA).trans_eq hd0.symm) zero_le)
        have hm0 : m (F ∩ A n) = 0 := nonpos_iff_eq_zero.mp (ge_of_tendsto
          (by
            have hreal : Tendsto (fun r : ℝ ↦ r ^ t) (𝓝[>] 0) (𝓝 0) := by
              simpa [Real.zero_rpow ht0.ne'] using
                ((Real.continuous_rpow_const ht0.le).tendsto 0).mono_left nhdsWithin_le_nhds
            simpa only [Function.comp_def, ENNReal.ofReal_zero] using
              (ENNReal.continuous_ofReal.tendsto 0).comp hreal)
          (Filter.mem_of_superset (Ioo_mem_nhdsGT hρ_pos) fun r hr ↦
            (hm_mono (hsub_sing.trans (singleton_subset_iff.mpr (mem_ball_self hr.1)))).trans
              (hball x hxF r hr.1 hr.2.le)))
        rw [hm0]; exact zero_le
      · set d : ℝ := (Metric.ediam (A n)).toReal
        have hd_real_pos : 0 < d := ENNReal.toReal_pos hd_pos.ne' hed_ne_top
        have hd_ofReal : ENNReal.ofReal d = Metric.ediam (A n) := ENNReal.ofReal_toReal hed_ne_top
        have hd_le : d ≤ ρ / 2 := by
          simpa [ENNReal.toReal_ofReal (half_pos hρ_pos).le] using
            ENNReal.toReal_mono ENNReal.ofReal_ne_top (hdiam n)
        have hsub_ball : F ∩ A n ⊆ Metric.ball x (2 * d) := fun z ⟨_, hzA⟩ ↦ by
          rw [Metric.mem_ball]
          have hdz : dist z x ≤ d := dist_edist z x ▸
            ENNReal.toReal_mono hed_ne_top (edist_le_ediam_of_mem hzA hxA)
          linarith
        refine (hm_mono hsub_ball).trans
          ((hball x hxF (2 * d) (by linarith) (by linarith)).trans_eq ?_)
        rw [Real.mul_rpow zero_le_two hd_real_pos.le,
          ENNReal.ofReal_mul (Real.rpow_pos_of_pos zero_lt_two t).le,
          ← ENNReal.ofReal_rpow_of_pos hd_real_pos, hd_ofReal]
    have hcov_inter : F ⊆ ⋃ n, F ∩ A n := fun z hz ↦
      let ⟨n, hzn⟩ := mem_iUnion.mp (hFA hz); mem_iUnion.mpr ⟨n, hz, hzn⟩
    exact ((hm_mono hcov_inter).trans (hm_iUnion _)).trans
      ((tsum_le_tsum hpiece).trans_eq ENNReal.tsum_mul_left)
  have hH_ne0 : μH[(tnn : ℝ)] F ≠ 0 := fun h0 ↦ by
    rw [show (tnn : ℝ) = t from rfl] at h0; rw [h0, mul_zero] at hm_le_H
    exact hmF.ne' (nonpos_iff_eq_zero.mp hm_le_H)
  rw [show ENNReal.ofReal t = (tnn : ℝ≥0∞) from ENNReal.ofReal_coe_nnreal (p := tnn)]
  exact le_dimH_of_hausdorffMeasure_ne_zero hH_ne0

/-- **Hausdorff dimension lower bound (Mass Distribution Principle / Frostman)**: for any locally
finite measure $\mu$ on a metric space (no separability or `[BorelSpace X]` required), if
$0 < \mu(E)$ and $s \le \underline{d}_\mu(x)$ for all $x \in E$, then
$\mathrm{ofReal}(s) \le \dim_{\mathrm{H}}(E)$. -/
theorem ofReal_le_dimH_of_forall_le_lowerPointwiseDim {X : Type*} [MetricSpace X]
    [MeasurableSpace X] {μ : Measure X} [IsLocallyFiniteMeasure μ]
    {s : ℝ} {E : Set X} (hμE : 0 < μ E)
    (h : ∀ x ∈ E, ENNReal.ofReal s ≤ lowerPointwiseDim μ x) :
    ENNReal.ofReal s ≤ dimH E := by
  refine ofReal_le_of_forall_pos_lt fun t ht0 hts ↦ ?_
  let Em : ℕ → Set X := fun m ↦
    {x ∈ E | ∀ r : ℝ, 0 < r → r ≤ 1 / ((m : ℝ) + 1) →
      μ (Metric.ball x r) ≤ ENNReal.ofReal (r ^ t)}
  have hcov : E ⊆ ⋃ m : ℕ, Em m := fun x hx ↦
    let ⟨m, hm⟩ := exists_nat_of_eventually_nhdsGT_zero
      ((ofReal_le_lowerPointwiseDim_iff (exists_fin_ball_of_locallyFinite μ x) s).mp (h x hx) t hts)
    mem_iUnion.mpr ⟨m, hx, hm⟩
  obtain ⟨m, hm_pos⟩ := exists_pos_measure_inter_of_subset_iUnion hμE hcov
  exact (le_dimH_of_mass_bound ht0 (by positivity : (0 : ℝ) < 1 / ((m : ℝ) + 1)) (m := fun S ↦ μ S)
    measure_empty (fun _ _ hsub ↦ measure_mono hsub) (fun s ↦ measure_iUnion_le s) hm_pos
    fun x hx ↦ hx.2.2).trans (dimH_mono inter_subset_left)

private lemma dimH_le_of_closedBall_covers {X : Type*} [MetricSpace X] {t : ℝ} (ht0 : 0 < t)
    {E : Set X} (M : ℝ≥0∞) (hM : M ≠ ⊤)
    (hcov : ∀ δ : ℝ, 0 < δ → ∃ (U : Set E), U.Countable ∧ ∃ r : E → ℝ,
      (∀ b : U, 5 * r b.val ≤ δ) ∧ E ⊆ ⋃ b : U, Metric.closedBall b.val.val (5 * r b.val) ∧
      (∑' b : U, ENNReal.ofReal (2 * (5 * r b.val)) ^ t) ≤ M) :
    dimH E ≤ ENNReal.ofReal t := by
  borelize X; let tnn : ℝ≥0 := ⟨t, ht0.le⟩
  rw [show ENNReal.ofReal t = (tnn : ℝ≥0∞) from ENNReal.ofReal_coe_nnreal (p := tnn)]
  refine dimH_le_of_hausdorffMeasure_ne_top <| ne_top_of_le_ne_top hM <|
    TauCeti.hausdorffMeasure_le_of_forall_exists_closedBall_cover fun δ hδ ε _ ↦ ?_
  obtain ⟨U, hU_cnt, r, hrδ, hE_sub, hsum⟩ := hcov δ hδ
  have : Countable U := hU_cnt.to_subtype
  exact ⟨U, inferInstance, fun b ↦ b.val.val, fun b ↦ 5 * r b.val, hrδ, hE_sub, hsum.trans
      le_self_add⟩

/-- **Hausdorff dimension upper bound (Rogers–Taylor–Tricot / Frostman)**: for any finite measure
$\mu$ on a separable metric space with measurable open sets, if $\underline{d}_\mu(x) \le s$
($s \ge 0$) for all $x \in E$, then $\dim_{\mathrm{H}}(E) \le s$. -/
theorem dimH_le_of_forall_lowerPointwiseDim_le {X : Type*} [MetricSpace X] [SeparableSpace X]
    [MeasurableSpace X] [OpensMeasurableSpace X] {μ : Measure X} [IsFiniteMeasure μ]
    {s : ℝ} (hs : 0 ≤ s) {E : Set X}
    (h : ∀ x ∈ E, lowerPointwiseDim μ x ≤ ENNReal.ofReal s) :
    dimH E ≤ ENNReal.ofReal s := by
  classical
  refine le_ofReal_of_forall_gt hs fun t hst ↦ ?_
  have ht_pos : 0 < t := hs.trans_lt hst
  refine dimH_le_of_closedBall_covers ht_pos (ENNReal.ofReal (10 ^ t) * μ Set.univ)
    (ENNReal.mul_lt_top ENNReal.ofReal_lt_top (measure_lt_top μ Set.univ)).ne fun δ hδ ↦ ?_
  have hex_r : ∀ a : E, ∃ r : ℝ, 0 < r ∧ r < δ / 5 ∧
      ENNReal.ofReal (r ^ t) ≤ μ (Metric.ball a.val r) := fun a ↦ by
    have hfreq := (lowerPointwiseDim_le_ofReal_iff hs).mp (h a.val a.property) t hst
    have hδ5 : 0 < δ / 5 := div_pos hδ (by norm_num : (0 : ℝ) < 5)
    obtain ⟨r, hmr, hr⟩ := (hfreq.and_eventually (Ioo_mem_nhdsGT hδ5)).exists
    exact ⟨r, hr.1, hr.2, hmr⟩
  choose r hr_pos hr_lt hr_meas using hex_r
  obtain ⟨U, _, hU_disj, hU_cov⟩ :=
    Vitali.exists_disjoint_subfamily_covering_enlargement_closedBall
      (Set.univ : Set E) (fun a : E ↦ a.val) r (δ / 5) (fun a _ ↦ (hr_lt a).le) 5 (by norm_num)
  have hU_cnt : U.Countable := hU_disj.countable_of_nonempty_interior fun a _ ↦
    ⟨a.val, interior_maximal ball_subset_closedBall Metric.isOpen_ball (mem_ball_self (hr_pos a))⟩
  have : Countable U := hU_cnt.to_subtype
  refine ⟨U, hU_cnt, r, fun b ↦ by linarith [hr_lt b.val], fun x hx ↦
    let ⟨b, hbU, hsub⟩ := hU_cov ⟨x, hx⟩ trivial
    mem_iUnion.mpr ⟨⟨b, hbU⟩, hsub (mem_closedBall_self (hr_pos ⟨x, hx⟩).le)⟩, ?_⟩
  have hterm : ∀ b : U, ENNReal.ofReal (2 * (5 * r b.val)) ^ t ≤
      ENNReal.ofReal (10 ^ t) * μ (Metric.ball b.val.val (r b.val)) := fun b ↦ by
    rw [show 2 * (5 * r b.val) =
        10 * r b.val by ring, ofReal_mul_rpow_eq (by norm_num) (hr_pos b.val)]
    exact mul_right_mono (hr_meas b.val)
  have hdisj : Pairwise (Function.onFun Disjoint fun b : U ↦ Metric.ball b.val.val (r b.val)) :=
    fun b₁ b₂ hne ↦ (hU_disj b₁.property b₂.property fun heq ↦ hne (Subtype.ext heq)).mono
      ball_subset_closedBall ball_subset_closedBall
  calc (∑' b : U, ENNReal.ofReal (2 * (5 * r b.val)) ^ t)
        ≤ ∑' b : U, ENNReal.ofReal (10 ^ t) * μ (Metric.ball b.val.val (r b.val)) :=
            tsum_le_tsum hterm
    _ = ENNReal.ofReal (10 ^ t) * ∑' b : U, μ (Metric.ball b.val.val (r b.val)) :=
        ENNReal.tsum_mul_left
    _ ≤ ENNReal.ofReal (10 ^ t) * μ Set.univ := mul_right_mono <| by
          rw [← measure_iUnion hdisj (fun _ ↦ Metric.isOpen_ball.measurableSet)]
          exact measure_mono (subset_univ _)

end SetDensityComparison

/-! ### Measure-Level Rogers–Taylor–Tricot / Cutler Theorems -/

section MeasureDensityComparison

section PackingMeasureDensity

variable {X : Type*} [PseudoMetricSpace X] [MeasurableSpace X]

/-- If $\overline{d}_\mu(x) \le s$ ($s \ge 0$) $\mu$-a.e. and $\mu$ is finite, then
$\overline{\dim}_{\mathrm{P}}(\mu) \le \mathrm{ofReal}(s)$. -/
theorem upperMeasurePackingDim_le_of_ae_upperPointwiseDim_le [OpensMeasurableSpace X]
    {μ : Measure X} [IsFiniteMeasure μ] {s : ℝ} (hs : 0 ≤ s)
    (h : ∀ᵐ x ∂μ, upperPointwiseDim μ x ≤ ENNReal.ofReal s) :
    upperMeasurePackingDim μ ≤ ENNReal.ofReal s :=
  (upperMeasurePackingDim_le_of_compl_eq_zero
    (B := {x | upperPointwiseDim μ x ≤ ENNReal.ofReal s}) (ae_iff.mp h)).trans
    (packingDim_le_of_forall_upperPointwiseDim_le hs fun _ hx ↦ hx)

/-- If $s \le \overline{d}_\mu(x)$ $\mu$-a.e. and $\mu$ is locally finite on a separable space,
then $\mathrm{ofReal}(s) \le \underline{\dim}_{\mathrm{P}}(\mu)$. -/
theorem ofReal_le_lowerMeasurePackingDim_of_ae_le_upperPointwiseDim [SeparableSpace X]
    {μ : Measure X} [IsLocallyFiniteMeasure μ] {s : ℝ}
    (h : ∀ᵐ x ∂μ, ENNReal.ofReal s ≤ upperPointwiseDim μ x) :
    ENNReal.ofReal s ≤ lowerMeasurePackingDim μ :=
  le_iInf₂ fun _ _ ↦ le_iInf fun hμB ↦
    (ofReal_le_packingDim_of_forall_le_upperPointwiseDim
      (measure_sdiff_pos_of_null hμB (ae_iff.mp h)) fun _ hx ↦ not_not.mp hx.2).trans
      (Metric.packingDim_mono sdiff_subset)

/-- **Exact packing dimension theorem**: if $\mu \ne 0$ is finite on a separable pseudometric space
with measurable open sets and $\overline{d}_\mu(x) = \mathrm{ofReal}(s)$ ($s \ge 0$) $\mu$-a.e.,
then `HasMeasurePackingDim μ (ENNReal.ofReal s)`. -/
theorem hasMeasurePackingDim_ofReal_of_ae_upperPointwiseDim_eq [SeparableSpace X]
    [OpensMeasurableSpace X] {μ : Measure X} [IsFiniteMeasure μ] (hμ : μ ≠ 0) {s : ℝ}
    (hs : 0 ≤ s) (h : ∀ᵐ x ∂μ, upperPointwiseDim μ x = ENNReal.ofReal s) :
    HasMeasurePackingDim μ (ENNReal.ofReal s) := by
  have hlo := ofReal_le_lowerMeasurePackingDim_of_ae_le_upperPointwiseDim (h.mono fun _ hx ↦ hx.ge)
  have hhi := upperMeasurePackingDim_le_of_ae_upperPointwiseDim_le hs (h.mono fun _ hx ↦ hx.le)
  have hmid := lowerMeasurePackingDim_le_upperMeasurePackingDim hμ
  exact ⟨le_antisymm (hmid.trans hhi) hlo, le_antisymm hhi (hlo.trans hmid)⟩

/-- Exact lower-threshold characterization of `lowerMeasurePackingDim` via `upperPointwiseDim`. -/
theorem ofReal_le_lowerMeasurePackingDim_iff [SeparableSpace X] [OpensMeasurableSpace X]
    {μ : Measure X} [IsFiniteMeasure μ] {s : ℝ} (hs : 0 ≤ s) :
    ENNReal.ofReal s ≤ lowerMeasurePackingDim μ ↔
      ∀ᵐ x ∂μ, ENNReal.ofReal s ≤ upperPointwiseDim μ x :=
  ofReal_le_lower_iff_aux (measurable_upperPointwiseDim μ)
    (fun ht _ hE ↦ packingDim_le_of_forall_upperPointwiseDim_le ht hE)
    (fun hae ↦ ofReal_le_lowerMeasurePackingDim_of_ae_le_upperPointwiseDim hae) hs

/-- Exact upper-threshold characterization of `upperMeasurePackingDim` via `upperPointwiseDim`. -/
theorem upperMeasurePackingDim_le_ofReal_iff [SeparableSpace X] [OpensMeasurableSpace X]
    {μ : Measure X} [IsFiniteMeasure μ] {s : ℝ} (hs : 0 ≤ s) :
    upperMeasurePackingDim μ ≤ ENNReal.ofReal s ↔
      ∀ᵐ x ∂μ, upperPointwiseDim μ x ≤ ENNReal.ofReal s :=
  upper_le_ofReal_iff_aux (fun _ _ h ↦ Metric.packingDim_mono h)
    (fun hpos hE ↦ ofReal_le_packingDim_of_forall_le_upperPointwiseDim hpos hE)
    (fun ht hae ↦ upperMeasurePackingDim_le_of_ae_upperPointwiseDim_le ht hae) hs

/-- **Exact packing dimensionality criterion (`iff`)**: for $\mu \ne 0$ finite and $s \ge 0$,
`HasMeasurePackingDim μ (ENNReal.ofReal s)` iff $\overline{d}_\mu(x) = \mathrm{ofReal}(s)$ a.e. -/
theorem hasMeasurePackingDim_ofReal_iff [SeparableSpace X] [OpensMeasurableSpace X]
    {μ : Measure X} [IsFiniteMeasure μ] (hμ : μ ≠ 0) {s : ℝ} (hs : 0 ≤ s) :
    HasMeasurePackingDim μ (ENNReal.ofReal s) ↔
      ∀ᵐ x ∂μ, upperPointwiseDim μ x = ENNReal.ofReal s := by
  refine ⟨fun ⟨hlo, hhi⟩ ↦ ?_, hasMeasurePackingDim_ofReal_of_ae_upperPointwiseDim_eq hμ hs⟩
  filter_upwards [(ofReal_le_lowerMeasurePackingDim_iff hs).mp hlo.ge,
    (upperMeasurePackingDim_le_ofReal_iff hs).mp hhi.le] with _ hx1 hx2
  exact le_antisymm hx2 hx1

/-- Cutler essential-infimum identity: $\underline{\dim}_{\mathrm{P}}(\mu) =
\mathrm{ess\,inf}_\mu \overline{d}_\mu$. -/
theorem lowerMeasurePackingDim_eq_liminf_ae [SeparableSpace X] [OpensMeasurableSpace X]
    {μ : Measure X} [IsFiniteMeasure μ] :
    lowerMeasurePackingDim μ = Filter.liminf (upperPointwiseDim μ) (ae μ) :=
  eq_of_ofReal_le_iff fun _ hs ↦
    (ofReal_le_lowerMeasurePackingDim_iff hs).trans (ofReal_le_liminf_ae_iff hs).symm

/-- Cutler essential-supremum identity: $\overline{\dim}_{\mathrm{P}}(\mu) =
\mathrm{ess\,sup}_\mu \overline{d}_\mu$. -/
theorem upperMeasurePackingDim_eq_limsup_ae [SeparableSpace X] [OpensMeasurableSpace X]
    {μ : Measure X} [IsFiniteMeasure μ] :
    upperMeasurePackingDim μ = Filter.limsup (upperPointwiseDim μ) (ae μ) :=
  eq_of_le_ofReal_iff fun _ hs ↦
    (upperMeasurePackingDim_le_ofReal_iff hs).trans (limsup_ae_le_ofReal_iff hs).symm

end PackingMeasureDensity

section HausdorffMeasureDensity

variable {X : Type*} [MetricSpace X] [MeasurableSpace X]

/-- If $\underline{d}_\mu(x) \le s$ ($s \ge 0$) $\mu$-a.e. and $\mu$ is finite on a separable
metric space, then $\overline{\dim}_{\mathrm{H}}(\mu) \le \mathrm{ofReal}(s)$. -/
theorem upperMeasureHausdorffDim_le_of_ae_lowerPointwiseDim_le [SeparableSpace X]
    [OpensMeasurableSpace X] {μ : Measure X} [IsFiniteMeasure μ] {s : ℝ} (hs : 0 ≤ s)
    (h : ∀ᵐ x ∂μ, lowerPointwiseDim μ x ≤ ENNReal.ofReal s) :
    upperMeasureHausdorffDim μ ≤ ENNReal.ofReal s :=
  (upperMeasureHausdorffDim_le_of_compl_eq_zero
    (B := {x | lowerPointwiseDim μ x ≤ ENNReal.ofReal s}) (ae_iff.mp h)).trans
    (dimH_le_of_forall_lowerPointwiseDim_le hs fun _ hx ↦ hx)

/-- If $s \le \underline{d}_\mu(x)$ $\mu$-a.e. and $\mu$ is locally finite on a metric space
(no separability required), then $\mathrm{ofReal}(s) \le \underline{\dim}_{\mathrm{H}}(\mu)$. -/
theorem ofReal_le_lowerMeasureHausdorffDim_of_ae_le_lowerPointwiseDim {μ : Measure X}
    [IsLocallyFiniteMeasure μ] {s : ℝ}
    (h : ∀ᵐ x ∂μ, ENNReal.ofReal s ≤ lowerPointwiseDim μ x) :
    ENNReal.ofReal s ≤ lowerMeasureHausdorffDim μ :=
  le_iInf₂ fun _ _ ↦ le_iInf fun hμB ↦
    (ofReal_le_dimH_of_forall_le_lowerPointwiseDim
      (measure_sdiff_pos_of_null hμB (ae_iff.mp h)) fun _ hx ↦ not_not.mp hx.2).trans
      (dimH_mono sdiff_subset)

/-- **Exact Hausdorff dimension theorem**: if $\mu \ne 0$ is finite on a separable metric space
with measurable open sets and $\underline{d}_\mu(x) = \mathrm{ofReal}(s)$ ($s \ge 0$) $\mu$-a.e.,
then `HasMeasureHausdorffDim μ (ENNReal.ofReal s)`. -/
theorem hasMeasureHausdorffDim_ofReal_of_ae_lowerPointwiseDim_eq [SeparableSpace X]
    [OpensMeasurableSpace X] {μ : Measure X} [IsFiniteMeasure μ] (hμ : μ ≠ 0) {s : ℝ}
    (hs : 0 ≤ s) (h : ∀ᵐ x ∂μ, lowerPointwiseDim μ x = ENNReal.ofReal s) :
    HasMeasureHausdorffDim μ (ENNReal.ofReal s) := by
  have hlo := ofReal_le_lowerMeasureHausdorffDim_of_ae_le_lowerPointwiseDim
    (h.mono fun _ hx ↦ hx.ge)
  have hhi := upperMeasureHausdorffDim_le_of_ae_lowerPointwiseDim_le hs (h.mono fun _ hx ↦ hx.le)
  have hmid := lowerMeasureHausdorffDim_le_upperMeasureHausdorffDim hμ
  exact ⟨le_antisymm (hmid.trans hhi) hlo, le_antisymm hhi (hlo.trans hmid)⟩

/-- Exact lower-threshold characterization of `lowerMeasureHausdorffDim` via `lowerPointwiseDim`. -/
theorem ofReal_le_lowerMeasureHausdorffDim_iff [SeparableSpace X] [OpensMeasurableSpace X]
    {μ : Measure X} [IsFiniteMeasure μ] {s : ℝ} (hs : 0 ≤ s) :
    ENNReal.ofReal s ≤ lowerMeasureHausdorffDim μ ↔
      ∀ᵐ x ∂μ, ENNReal.ofReal s ≤ lowerPointwiseDim μ x :=
  ofReal_le_lower_iff_aux (measurable_lowerPointwiseDim μ)
    (fun ht _ hE ↦ dimH_le_of_forall_lowerPointwiseDim_le ht hE)
    (fun hae ↦ ofReal_le_lowerMeasureHausdorffDim_of_ae_le_lowerPointwiseDim hae) hs

/-- Exact upper-threshold characterization of `upperMeasureHausdorffDim` via `lowerPointwiseDim`. -/
theorem upperMeasureHausdorffDim_le_ofReal_iff [SeparableSpace X] [OpensMeasurableSpace X]
    {μ : Measure X} [IsFiniteMeasure μ] {s : ℝ} (hs : 0 ≤ s) :
    upperMeasureHausdorffDim μ ≤ ENNReal.ofReal s ↔
      ∀ᵐ x ∂μ, lowerPointwiseDim μ x ≤ ENNReal.ofReal s :=
  upper_le_ofReal_iff_aux (fun _ _ h ↦ dimH_mono h)
    (fun hpos hE ↦ ofReal_le_dimH_of_forall_le_lowerPointwiseDim hpos hE)
    (fun ht hae ↦ upperMeasureHausdorffDim_le_of_ae_lowerPointwiseDim_le ht hae) hs

/-- **Exact Hausdorff dimensionality criterion (`iff`)**: for $\mu \ne 0$ finite and $s \ge 0$,
`HasMeasureHausdorffDim μ (ENNReal.ofReal s)` iff $\underline{d}_\mu(x) = \mathrm{ofReal}(s)$
a.e. -/
theorem hasMeasureHausdorffDim_ofReal_iff [SeparableSpace X] [OpensMeasurableSpace X]
    {μ : Measure X} [IsFiniteMeasure μ] (hμ : μ ≠ 0) {s : ℝ} (hs : 0 ≤ s) :
    HasMeasureHausdorffDim μ (ENNReal.ofReal s) ↔
      ∀ᵐ x ∂μ, lowerPointwiseDim μ x = ENNReal.ofReal s := by
  refine ⟨fun ⟨hlo, hhi⟩ ↦ ?_, hasMeasureHausdorffDim_ofReal_of_ae_lowerPointwiseDim_eq hμ hs⟩
  filter_upwards [(ofReal_le_lowerMeasureHausdorffDim_iff hs).mp hlo.ge,
    (upperMeasureHausdorffDim_le_ofReal_iff hs).mp hhi.le] with _ hx1 hx2
  exact le_antisymm hx2 hx1

/-- Cutler essential-infimum identity: $\underline{\dim}_{\mathrm{H}}(\mu) =
\mathrm{ess\,inf}_\mu \underline{d}_\mu$. -/
theorem lowerMeasureHausdorffDim_eq_liminf_ae [SeparableSpace X] [OpensMeasurableSpace X]
    {μ : Measure X} [IsFiniteMeasure μ] :
    lowerMeasureHausdorffDim μ = Filter.liminf (lowerPointwiseDim μ) (ae μ) :=
  eq_of_ofReal_le_iff fun _ hs ↦
    (ofReal_le_lowerMeasureHausdorffDim_iff hs).trans (ofReal_le_liminf_ae_iff hs).symm

/-- Cutler essential-supremum identity: $\overline{\dim}_{\mathrm{H}}(\mu) =
\mathrm{ess\,sup}_\mu \underline{d}_\mu$. -/
theorem upperMeasureHausdorffDim_eq_limsup_ae [SeparableSpace X] [OpensMeasurableSpace X]
    {μ : Measure X} [IsFiniteMeasure μ] :
    upperMeasureHausdorffDim μ = Filter.limsup (lowerPointwiseDim μ) (ae μ) :=
  eq_of_le_ofReal_iff fun _ hs ↦
    (upperMeasureHausdorffDim_le_ofReal_iff hs).trans (limsup_ae_le_ofReal_iff hs).symm

end HausdorffMeasureDensity

end MeasureDensityComparison

/-! ### Concrete Nontrivial Witnesses -/

section DiracWitnesses

/-- A Dirac mass $\delta_x$ has lower Hausdorff dimension `0`. -/
@[simp, grind =] theorem lowerMeasureHausdorffDim_dirac {X : Type*} [EMetricSpace X]
    [MeasurableSpace X] [MeasurableSingletonClass X] (x : X) :
    lowerMeasureHausdorffDim (Measure.dirac x) = 0 :=
  le_antisymm ((lowerMeasureHausdorffDim_le_of_measurableSet_of_pos (measurableSet_singleton x)
    (by simp)).trans_eq (dimH_singleton x)) zero_le

/-- A Dirac mass $\delta_x$ has upper Hausdorff dimension `0`. -/
@[simp, grind =] theorem upperMeasureHausdorffDim_dirac {X : Type*} [EMetricSpace X]
    [MeasurableSpace X] [MeasurableSingletonClass X] (x : X) :
    upperMeasureHausdorffDim (Measure.dirac x) = 0 :=
  le_antisymm ((upperMeasureHausdorffDim_le_of_compl_eq_zero (B := {x}) (by simp)).trans_eq
    (dimH_singleton x)) zero_le

/-- A Dirac mass $\delta_x$ has exact Hausdorff dimension `0` when singletons are measurable. -/
theorem hasMeasureHausdorffDim_dirac {X : Type*} [EMetricSpace X] [MeasurableSpace X]
    [MeasurableSingletonClass X] (x : X) : HasMeasureHausdorffDim (Measure.dirac x) 0 :=
  ⟨lowerMeasureHausdorffDim_dirac x, upperMeasureHausdorffDim_dirac x⟩

/-- A Dirac mass $\delta_x$ has lower packing dimension `0`. -/
@[simp, grind =] theorem lowerMeasurePackingDim_dirac {X : Type*} [PseudoMetricSpace X]
    [MeasurableSpace X] [MeasurableSingletonClass X] (x : X) :
    lowerMeasurePackingDim (Measure.dirac x) = 0 :=
  le_antisymm ((lowerMeasurePackingDim_le_of_measurableSet_of_pos (measurableSet_singleton x)
    (by simp)).trans_eq (Metric.packingDim_singleton x)) zero_le

/-- A Dirac mass $\delta_x$ has upper packing dimension `0`. -/
@[simp, grind =] theorem upperMeasurePackingDim_dirac {X : Type*} [PseudoMetricSpace X]
    [MeasurableSpace X] [MeasurableSingletonClass X] (x : X) :
    upperMeasurePackingDim (Measure.dirac x) = 0 :=
  le_antisymm ((upperMeasurePackingDim_le_of_compl_eq_zero (B := {x}) (by simp)).trans_eq
    (Metric.packingDim_singleton x)) zero_le

/-- A Dirac mass $\delta_x$ has exact packing dimension `0` when singletons are measurable. -/
theorem hasMeasurePackingDim_dirac {X : Type*} [PseudoMetricSpace X] [MeasurableSpace X]
    [MeasurableSingletonClass X] (x : X) : HasMeasurePackingDim (Measure.dirac x) 0 :=
  ⟨lowerMeasurePackingDim_dirac x, upperMeasurePackingDim_dirac x⟩

end DiracWitnesses

section RealWitnesses

private lemma eventually_pointwiseDimRatio_volume_restrict_Icc {x : ℝ}
    (hx : x ∈ Set.Ioo (0 : ℝ) 1) :
    ∀ᶠ r : ℝ in 𝓝[>] 0,
      pointwiseDimRatio (volume.restrict (Set.Icc (0 : ℝ) 1)) x r =
        pointwiseDimRatio (volume : Measure ℝ) x r := by
  filter_upwards [Ioo_mem_nhdsGT (lt_min hx.1 (sub_pos.mpr hx.2))] with r hr
  have hsub : Metric.ball x r ⊆ Set.Icc (0 : ℝ) 1 := fun y hy ↦ by
    rw [Metric.mem_ball, Real.dist_eq, abs_lt] at hy
    exact ⟨by linarith [hr.2.trans_le (min_le_left _ _)],
      by linarith [hr.2.trans_le (min_le_right _ _)]⟩
  have hmeq : (volume.restrict (Set.Icc (0 : ℝ) 1)) (Metric.ball x r) =
      volume (Metric.ball x r) := by
    rw [Measure.restrict_apply Metric.isOpen_ball.measurableSet, inter_eq_left.mpr hsub]
  simp only [pointwiseDimRatio_def, Measure.real, hmeq]

private lemma ae_mem_Ioo_volume_restrict_Icc :
    ∀ᵐ x ∂(volume.restrict (Set.Icc (0 : ℝ) 1)), x ∈ Set.Ioo (0 : ℝ) 1 := by
  rw [ae_iff]; change (volume.restrict (Set.Icc (0 : ℝ) 1)) (Set.Ioo (0 : ℝ) 1)ᶜ = 0
  rw [Measure.restrict_apply measurableSet_Ioo.compl]
  have hsub : (Set.Ioo (0 : ℝ) 1)ᶜ ∩ Set.Icc (0 : ℝ) 1 ⊆ ({0, 1} : Set ℝ) := fun x ⟨hx1, hx2⟩ ↦ by
    simp only [mem_compl_iff, mem_Ioo, not_and_or, not_lt] at hx1
    exact hx1.elim (fun h ↦ Or.inl (le_antisymm h hx2.1)) (fun h ↦ Or.inr (le_antisymm hx2.2 h))
  exact measure_mono_null hsub
    ((Set.finite_insert.mpr (Set.finite_singleton (1 : ℝ))).measure_zero volume)

private lemma volume_restrict_Icc_ne_zero :
    (volume.restrict (Set.Icc (0 : ℝ) 1) : Measure ℝ) ≠ 0 := fun h ↦ by
  have h1 : (volume.restrict (Set.Icc (0 : ℝ) 1)) Set.univ = 1 := by simp [Real.volume_Icc]
  rw [h] at h1; simp at h1

private lemma volume_Icc_add_dirac_compl_null :
    (volume.restrict (Set.Icc (0 : ℝ) 1) + Measure.dirac (2 : ℝ))
      (Set.Icc (0 : ℝ) 1 ∪ {2})ᶜ = 0 := by
  have h1 : volume.restrict (Set.Icc (0 : ℝ) 1) (Set.Icc (0 : ℝ) 1 ∪ {2})ᶜ = 0 := by
    rw [Measure.restrict_apply (isClosed_Icc.union isClosed_singleton).measurableSet.compl]
    exact measure_mono_null (fun _ ⟨hx1, hx2⟩ ↦ (hx1 (Or.inl hx2)).elim) measure_empty
  have h2 : Measure.dirac (2 : ℝ) (Set.Icc (0 : ℝ) 1 ∪ {2})ᶜ = 0 := by simp
  change volume.restrict (Set.Icc (0 : ℝ) 1) _ + Measure.dirac (2 : ℝ) _ = 0
  rw [h1, h2, add_zero]

/-- One-dimensional Lebesgue measure restricted to $[0, 1]$ has exact Hausdorff dimension `1`. -/
theorem hasMeasureHausdorffDim_volume_Icc :
    HasMeasureHausdorffDim (volume.restrict (Set.Icc (0 : ℝ) 1)) 1 := by
  have : IsFiniteMeasure (volume.restrict (Set.Icc (0 : ℝ) 1)) := ⟨by simp [Real.volume_Icc]⟩
  rw [← ENNReal.ofReal_one]
  refine hasMeasureHausdorffDim_ofReal_of_ae_lowerPointwiseDim_eq
    volume_restrict_Icc_ne_zero zero_le_one ?_
  filter_upwards [ae_mem_Ioo_volume_restrict_Icc] with x hx
  rw [ENNReal.ofReal_one, lowerPointwiseDim_def,
    Filter.liminf_congr (eventually_pointwiseDimRatio_volume_restrict_Icc hx),
    ← lowerPointwiseDim_def, lowerPointwiseDim_volume]

/-- One-dimensional Lebesgue measure restricted to $[0, 1]$ has exact packing dimension `1`. -/
theorem hasMeasurePackingDim_volume_Icc :
    HasMeasurePackingDim (volume.restrict (Set.Icc (0 : ℝ) 1)) 1 := by
  have : IsFiniteMeasure (volume.restrict (Set.Icc (0 : ℝ) 1)) := ⟨by simp [Real.volume_Icc]⟩
  rw [← ENNReal.ofReal_one]
  refine hasMeasurePackingDim_ofReal_of_ae_upperPointwiseDim_eq
    volume_restrict_Icc_ne_zero zero_le_one ?_
  filter_upwards [ae_mem_Ioo_volume_restrict_Icc] with x hx
  rw [ENNReal.ofReal_one, upperPointwiseDim_def,
    Filter.limsup_congr (eventually_pointwiseDimRatio_volume_restrict_Icc hx),
    ← upperPointwiseDim_def, upperPointwiseDim_volume]

/-- The mixture $\mu = \lambda|_{[0, 1]} + \delta_2$ on $\mathbb{R}$ has
$\underline{\dim}_{\mathrm{H}}(\mu) = 0 < 1 = \overline{\dim}_{\mathrm{H}}(\mu)$, so it has no
exact Hausdorff dimension. -/
theorem not_exists_hasMeasureHausdorffDim_volume_Icc_add_dirac :
    let μ : Measure ℝ := volume.restrict (Set.Icc (0 : ℝ) 1) + Measure.dirac 2
    lowerMeasureHausdorffDim μ = 0 ∧ upperMeasureHausdorffDim μ = 1 ∧
      ¬ ∃ d : ℝ≥0∞, HasMeasureHausdorffDim μ d := by
  intro μ
  have hlo : lowerMeasureHausdorffDim μ = 0 := le_antisymm
    ((lowerMeasureHausdorffDim_le_of_measurableSet_of_pos (measurableSet_singleton 2)
      (by simp [μ])).trans_eq (dimH_singleton 2)) zero_le
  have hhi : upperMeasureHausdorffDim μ = 1 := le_antisymm
    ((upperMeasureHausdorffDim_le_of_compl_eq_zero volume_Icc_add_dirac_compl_null).trans <| by
      rw [dimH_union, dimH_singleton, max_eq_left zero_le]
      have hne : (interior (Set.Icc (0 : ℝ) 1)).Nonempty := by
        rw [interior_Icc]; exact nonempty_Ioo.mpr zero_lt_one
      simp [Real.dimH_of_nonempty_interior hne])
    (hasMeasureHausdorffDim_volume_Icc.2.symm.trans_le <|
      upperMeasureHausdorffDim_mono_of_absolutelyContinuous
        (Measure.absolutelyContinuous_of_le (Measure.le_add_right le_rfl)))
  exact ⟨hlo, hhi, fun ⟨_, h1, h2⟩ ↦ zero_ne_one ((hlo ▸ h1).trans (hhi ▸ h2).symm)⟩

/-- The mixture $\mu = \lambda|_{[0, 1]} + \delta_2$ on $\mathbb{R}$ has
$\underline{\dim}_{\mathrm{P}}(\mu) = 0 < 1 = \overline{\dim}_{\mathrm{P}}(\mu)$, so it has no
exact packing dimension. -/
theorem not_exists_hasMeasurePackingDim_volume_Icc_add_dirac :
    let μ : Measure ℝ := volume.restrict (Set.Icc (0 : ℝ) 1) + Measure.dirac 2
    lowerMeasurePackingDim μ = 0 ∧ upperMeasurePackingDim μ = 1 ∧
      ¬ ∃ d : ℝ≥0∞, HasMeasurePackingDim μ d := by
  intro μ
  have hlo : lowerMeasurePackingDim μ = 0 := le_antisymm
    ((lowerMeasurePackingDim_le_of_measurableSet_of_pos (measurableSet_singleton 2)
      (by simp [μ])).trans_eq (Metric.packingDim_singleton 2)) zero_le
  have hhi : upperMeasurePackingDim μ = 1 := le_antisymm
    ((upperMeasurePackingDim_le_of_compl_eq_zero volume_Icc_add_dirac_compl_null).trans <| by
      rw [Metric.packingDim_union, Metric.packingDim_singleton, max_eq_left zero_le,
        Metric.packingDim_Icc_zero_one])
    (hasMeasurePackingDim_volume_Icc.2.symm.trans_le <|
      upperMeasurePackingDim_mono_of_absolutelyContinuous
        (Measure.absolutelyContinuous_of_le (Measure.le_add_right le_rfl)))
  exact ⟨hlo, hhi, fun ⟨_, h1, h2⟩ ↦ zero_ne_one ((hlo ▸ h1).trans (hhi ▸ h2).symm)⟩

end RealWitnesses

end MeasureTheory
