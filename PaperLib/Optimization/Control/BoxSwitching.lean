module

public import Mathlib.MeasureTheory.Integral.Bochner.Set
public import Mathlib.MeasureTheory.Measure.OpenPos

import Mathlib.MeasureTheory.Function.AEEqOfIntegral

/-!
# Box-Constrained Variational Switching Conditions

Reusable measure-theoretic and topological foundations for first-order switching conditions of
box-constrained optimal control problems: given a measure space `(α, ν)`, a measurable set
`S : Set α`, an upper box bound `uMax : ℝ`, a box-admissible function `u : α → ℝ` (`0 ≤ u ≤ uMax`
a.e. on `S`), and a dual/switching multiplier `φ : α → ℝ` satisfying the variational inequality
`∫ x in S, φ x * (v x - u x) ∂ν ≤ 0` for all box-admissible competitors `v`, characterize the three
pointwise regimes (`u = 0 → φ ≤ 0`, `u ∈ (0, uMax) → φ = 0`, `u = uMax → 0 ≤ φ`) almost everywhere
on `S`, under local integrability on `σ`-finite sets, and everywhere on open sets for continuous
data under open-positive measures.

## Main declarations

- `OptimalControl.IsBoxAdmissibleOn`, `OptimalControl.isBoxAdmissibleOn_def`,
  `OptimalControl.isBoxAdmissibleOn_iff`, `OptimalControl.IsBoxAdmissibleOn.mono`,
  `OptimalControl.IsBoxAdmissibleOn.ite`, `OptimalControl.IsBoxAdmissibleOn.piecewise`,
  `OptimalControl.IsBoxAdmissibleOn.piecewise_restrict`,
  `OptimalControl.IsBoxAdmissibleOn.indicator`, `OptimalControl.IsBoxAdmissibleOn.convex`,
  `OptimalControl.IsBoxAdmissibleOn.integrableOn_mul`,
  `OptimalControl.IsBoxAdmissibleOn.integrableOn_mul_sub`: box admissibility on `(S, ν)` and
  structural closures.
- `OptimalControl.ae_nonpos_of_box_variational_lt_upper`,
  `OptimalControl.ae_nonneg_of_box_variational_pos`,
  `OptimalControl.ae_nonpos_of_box_variational_eq_zero`,
  `OptimalControl.ae_eq_zero_of_box_variational_mem_Ioo`,
  `OptimalControl.ae_nonneg_of_box_variational_eq_upper`,
  `OptimalControl.box_variational_switching_ae`,
  `OptimalControl.box_variational_of_switching_ae`,
  `OptimalControl.box_variational_iff_switching_ae`,
  `OptimalControl.ae_eq_zero_of_box_variational_neg`,
  `OptimalControl.ae_eq_upper_of_box_variational_pos`: global measure-space switching necessity,
  sufficiency, equivalence, and bang-bang sign determination.
- `OptimalControl.box_variational_switching_ae_of_local`,
  `OptimalControl.box_variational_switching_ae_of_local_setIntegral`: `σ`-finite local
  integrability switching theorems.
- `OptimalControl.box_variational_switching_continuousOn`,
  `OptimalControl.box_variational_switching_continuousOn_of_vi`,
  `OptimalControl.box_variational_switching_continuousOn_of_local`: topological upgrades from
  `(ν.restrict S)`-almost everywhere switching to pointwise `∀ x ∈ S` for continuous `u` and `φ` on
  open sets under `Measure.IsOpenPosMeasure`.

## References

* Jiguang Yu, Louis Shuo Wang, Ye Liang, *Age-Structured Harvesting Models: A Structural
  Comparison of Rate-Control and Effort-Control Optimality Systems*, arXiv:2603.09767 (2026)
  (source licensed under CC BY 4.0).
-/

public section

open Filter MeasureTheory Set
open scoped Topology ENNReal

namespace OptimalControl

/-! ### 1. Box-Admissible Functions on Measure Spaces -/

section BoxAdmissible

/-- A real-valued function `u : α → ℝ` is **box-admissible on `S` with upper bound `uMax`**
relative to a measure `ν` if `u` is `(ν.restrict S)`-almost everywhere strongly measurable and
takes values in `Set.Icc 0 uMax` almost everywhere on `ν.restrict S`. -/
@[expose]
def IsBoxAdmissibleOn {α : Type*} [MeasurableSpace α] (uMax : ℝ) (S : Set α) (ν : Measure α)
    (u : α → ℝ) : Prop :=
  AEStronglyMeasurable u (ν.restrict S) ∧ ∀ᵐ x ∂(ν.restrict S), u x ∈ Set.Icc 0 uMax

variable {α : Type*} [MeasurableSpace α] {uMax : ℝ} {S : Set α} {ν : Measure α}
  {u v f g : α → ℝ}

/-- Definitional unfolding of `OptimalControl.IsBoxAdmissibleOn`. -/
lemma isBoxAdmissibleOn_def (uMax : ℝ) (S : Set α) (ν : Measure α) (u : α → ℝ) :
    IsBoxAdmissibleOn uMax S ν u =
      (AEStronglyMeasurable u (ν.restrict S) ∧ ∀ᵐ x ∂(ν.restrict S), u x ∈ Set.Icc 0 uMax) :=
  rfl

/-- Unfolding characterization of `OptimalControl.IsBoxAdmissibleOn`. -/
lemma isBoxAdmissibleOn_iff :
    IsBoxAdmissibleOn uMax S ν u ↔
      AEStronglyMeasurable u (ν.restrict S) ∧ ∀ᵐ x ∂(ν.restrict S), u x ∈ Set.Icc 0 uMax :=
  Iff.rfl

/-- Extract `(ν.restrict S)`-almost everywhere strong measurability from box admissibility. -/
lemma IsBoxAdmissibleOn.aestronglyMeasurable (hu : IsBoxAdmissibleOn uMax S ν u) :
    AEStronglyMeasurable u (ν.restrict S) :=
  hu.1

/-- Extract `(ν.restrict S)`-almost everywhere membership in `Set.Icc 0 uMax`. -/
lemma IsBoxAdmissibleOn.ae_mem_Icc (hu : IsBoxAdmissibleOn uMax S ν u) :
    ∀ᵐ x ∂(ν.restrict S), u x ∈ Set.Icc 0 uMax :=
  hu.2

/-- Extract `(ν.restrict S)`-almost everywhere nonnegativity from box admissibility. -/
lemma IsBoxAdmissibleOn.ae_nonneg (hu : IsBoxAdmissibleOn uMax S ν u) :
    ∀ᵐ x ∂(ν.restrict S), 0 ≤ u x :=
  hu.2.mono fun _ hx ↦ hx.1

/-- Extract `(ν.restrict S)`-almost everywhere upper bound `u x ≤ uMax` from box admissibility. -/
lemma IsBoxAdmissibleOn.ae_le (hu : IsBoxAdmissibleOn uMax S ν u) :
    ∀ᵐ x ∂(ν.restrict S), u x ≤ uMax :=
  hu.2.mono fun _ hx ↦ hx.2

/-- Box admissibility is invariant under `(ν.restrict S)`-almost-everywhere equality. -/
theorem IsBoxAdmissibleOn.congr_ae (hu : IsBoxAdmissibleOn uMax S ν u)
    (huv : u =ᵐ[ν.restrict S] v) : IsBoxAdmissibleOn uMax S ν v :=
  ⟨hu.1.congr huv, hu.2.mp (huv.mono fun _ h hx ↦ h ▸ hx)⟩

/-- Any constant `c ∈ Set.Icc 0 uMax` is box-admissible on `(S, ν)`. -/
theorem IsBoxAdmissibleOn.const {c : ℝ} (hc : c ∈ Set.Icc 0 uMax) :
    IsBoxAdmissibleOn uMax S ν (fun _ ↦ c) :=
  ⟨aestronglyMeasurable_const, Eventually.of_forall fun _ ↦ hc⟩

/-- The zero function is box-admissible on `(S, ν)` whenever `0 ≤ uMax`. -/
theorem isBoxAdmissibleOn_zero (huMax : 0 ≤ uMax) :
    IsBoxAdmissibleOn uMax S ν 0 :=
  IsBoxAdmissibleOn.const ⟨le_rfl, huMax⟩

/-- Restricting a box-admissible function to a subset `T ⊆ S`. -/
theorem IsBoxAdmissibleOn.mono (hu : IsBoxAdmissibleOn uMax S ν u) {T : Set α} (hTS : T ⊆ S) :
    IsBoxAdmissibleOn uMax T ν u :=
  ⟨hu.1.mono_measure (Measure.restrict_mono hTS le_rfl),
    ae_mono (Measure.restrict_mono hTS le_rfl) hu.2⟩

/-- Box admissibility passes to any smaller measure `μ ≤ ν`. -/
theorem IsBoxAdmissibleOn.mono_measure (hu : IsBoxAdmissibleOn uMax S ν u) {μ : Measure α}
    (hμν : μ ≤ ν) : IsBoxAdmissibleOn uMax S μ u :=
  ⟨hu.1.mono_measure (Measure.restrict_mono le_rfl hμν),
    ae_mono (Measure.restrict_mono le_rfl hμν) hu.2⟩

/-- Enlarging the upper bound `uMax ≤ uMax'` preserves box admissibility. -/
theorem IsBoxAdmissibleOn.mono_upper (hu : IsBoxAdmissibleOn uMax S ν u) {uMax' : ℝ}
    (hle : uMax ≤ uMax') : IsBoxAdmissibleOn uMax' S ν u :=
  ⟨hu.1, hu.2.mono fun _ hx ↦ ⟨hx.1, hx.2.trans hle⟩⟩

/-- Piecewise `if`-patching of two box-admissible functions along a measurable predicate `p`. -/
theorem IsBoxAdmissibleOn.ite {p : α → Prop} [DecidablePred p]
    (hp : MeasurableSet {x | p x}) (hf : IsBoxAdmissibleOn uMax S ν f)
    (hg : IsBoxAdmissibleOn uMax S ν g) :
    IsBoxAdmissibleOn uMax S ν (fun x ↦ if p x then f x else g x) := by
  refine ⟨?_, ?_⟩
  · have hpie : (fun x ↦ if p x then f x else g x) = ({x | p x}.piecewise f g) := rfl
    rw [hpie]
    exact (hf.1.mono_measure Measure.restrict_le_self).piecewise hp.nullMeasurableSet
      (hg.1.mono_measure Measure.restrict_le_self)
  · filter_upwards [hf.2, hg.2] with x hfx hgx
    by_cases hx : p x <;> simp [hx, hfx, hgx]

/-- Piecewise patching `Set.piecewise E f g` of two box-admissible functions along a
null-measurable set `E`. -/
theorem IsBoxAdmissibleOn.piecewise {E : Set α} [DecidablePred (· ∈ E)]
    (hE : NullMeasurableSet E (ν.restrict S)) (hf : IsBoxAdmissibleOn uMax S ν f)
    (hg : IsBoxAdmissibleOn uMax S ν g) :
    IsBoxAdmissibleOn uMax S ν (E.piecewise f g) := by
  refine ⟨(hf.1.mono_measure Measure.restrict_le_self).piecewise hE
    (hg.1.mono_measure Measure.restrict_le_self), ?_⟩
  filter_upwards [hf.2, hg.2] with x hfx hgx
  by_cases hx : x ∈ E <;> simp [Set.piecewise, hx, hfx, hgx]

/-- Piecewise patching of a function `f` box-admissible on `S ∩ E` with `g` box-admissible on
`S \ E` along a measurable set `E`. -/
theorem IsBoxAdmissibleOn.piecewise_restrict {E : Set α} [DecidablePred (· ∈ E)]
    (hE : MeasurableSet E) (hf : IsBoxAdmissibleOn uMax (S ∩ E) ν f)
    (hg : IsBoxAdmissibleOn uMax (S \ E) ν g) :
    IsBoxAdmissibleOn uMax S ν (E.piecewise f g) := by
  refine ⟨?_, ?_⟩
  · have hf' : AEStronglyMeasurable f ((ν.restrict S).restrict E) := by
      rw [Measure.restrict_restrict hE, Set.inter_comm]
      exact hf.1
    have hg' : AEStronglyMeasurable g ((ν.restrict S).restrict Eᶜ) := by
      rw [Measure.restrict_restrict hE.compl, ← Set.sdiff_eq_compl_inter]
      exact hg.1
    exact hf'.piecewise hE.nullMeasurableSet hg'
  · have hf_ae : ∀ᵐ x ∂(ν.restrict S), x ∈ E → f x ∈ Set.Icc 0 uMax := by
      rw [← ae_restrict_iff' hE, Measure.restrict_restrict hE, Set.inter_comm]
      exact hf.2
    have hg_ae : ∀ᵐ x ∂(ν.restrict S), x ∈ Eᶜ → g x ∈ Set.Icc 0 uMax := by
      rw [← ae_restrict_iff' hE.compl, Measure.restrict_restrict hE.compl,
        ← Set.sdiff_eq_compl_inter]
      exact hg.2
    filter_upwards [hf_ae, hg_ae] with x hfx hgx
    by_cases hx : x ∈ E
    · simpa [Set.piecewise, hx] using hfx hx
    · simpa [Set.piecewise, hx] using hgx hx

/-- Indicator truncation `E.indicator f` preserves box admissibility when `0 ≤ uMax`. -/
theorem IsBoxAdmissibleOn.indicator (huMax : 0 ≤ uMax) {E : Set α} (hE : MeasurableSet E)
    (hf : IsBoxAdmissibleOn uMax S ν f) :
    IsBoxAdmissibleOn uMax S ν (E.indicator f) := by
  classical
  simpa only [← Set.piecewise_eq_indicator] using
    hf.piecewise hE.nullMeasurableSet (isBoxAdmissibleOn_zero huMax)

/-- Convex combination closure of box admissibility on `(S, ν)`. -/
theorem IsBoxAdmissibleOn.convex {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hab : a + b = 1)
    (hf : IsBoxAdmissibleOn uMax S ν f) (hg : IsBoxAdmissibleOn uMax S ν g) :
    IsBoxAdmissibleOn uMax S ν (fun x ↦ a * f x + b * g x) := by
  refine ⟨(hf.1.const_mul a).add (hg.1.const_mul b), ?_⟩
  filter_upwards [hf.2, hg.2] with x hfx hgx
  have h0 : 0 ≤ a * f x + b * g x := add_nonneg (mul_nonneg ha hfx.1) (mul_nonneg hb hgx.1)
  have h1 : a * f x + b * g x ≤ uMax := by
    calc a * f x + b * g x ≤ a * uMax + b * uMax :=
          add_le_add (mul_le_mul_of_nonneg_left hfx.2 ha) (mul_le_mul_of_nonneg_left hgx.2 hb)
      _ = (a + b) * uMax := by ring
      _ = uMax := by rw [hab, one_mul]
  exact ⟨h0, h1⟩

/-- If `u` is box-admissible on `(S, ν)` and `φ` is integrable on `S`, then `φ * u` is integrable
on `S`. -/
theorem IsBoxAdmissibleOn.integrableOn_mul {φ : α → ℝ} (hu : IsBoxAdmissibleOn uMax S ν u)
    (hφ : IntegrableOn φ S ν) : IntegrableOn (fun x ↦ φ x * u x) S ν := by
  refine hφ.mul_bdd hu.1 ?_ (c := |uMax|)
  filter_upwards [hu.2] with x hx
  rw [Real.norm_eq_abs, abs_of_nonneg hx.1]
  exact hx.2.trans (le_abs_self uMax)

/-- If `u` and `v` are box-admissible on `(S, ν)` and `φ` is integrable on `S`, then
`φ * (v - u)` is integrable on `S`. -/
theorem IsBoxAdmissibleOn.integrableOn_mul_sub {φ : α → ℝ} (hu : IsBoxAdmissibleOn uMax S ν u)
    (hv : IsBoxAdmissibleOn uMax S ν v) (hφ : IntegrableOn φ S ν) :
    IntegrableOn (fun x ↦ φ x * (v x - u x)) S ν :=
  ((hv.integrableOn_mul hφ).sub (hu.integrableOn_mul hφ)).congr_fun_ae
    (Eventually.of_forall fun _ ↦ (mul_sub _ _ _).symm)

end BoxAdmissible

/-! ### 2. Global Measure-Theoretic Switching Conditions -/

section GlobalSwitching

variable {α : Type*} [MeasurableSpace α] {uMax : ℝ} {S : Set α} {ν : Measure α}
  {φ u : α → ℝ}

/-- Helper deducing `φ x ≤ 0` almost everywhere on `S` where `u x < uMax` from `0 ≤ uMax`,
`MeasurableSet S`, box admissibility, integrability of `φ`, and the box variational inequality. -/
theorem ae_nonpos_of_box_variational_lt_upper (huMax : 0 ≤ uMax) (hS : MeasurableSet S)
    (hu : IsBoxAdmissibleOn uMax S ν u) (hφ : IntegrableOn φ S ν)
    (hvi : ∀ v : α → ℝ, IsBoxAdmissibleOn uMax S ν v → ∫ x in S, φ x * (v x - u x) ∂ν ≤ 0) :
    ∀ᵐ x ∂(ν.restrict S), u x < uMax → φ x ≤ 0 := by
  classical
  let u' : α → ℝ := hu.1.mk u
  let φ' : α → ℝ := hφ.1.mk φ
  have hu'_meas : Measurable u' := hu.1.stronglyMeasurable_mk.measurable
  have hφ'_meas : Measurable φ' := hφ.1.stronglyMeasurable_mk.measurable
  let E : Set α := S ∩ {x | u' x < uMax ∧ 0 < φ' x}
  have hE : MeasurableSet E :=
    hS.inter ((hu'_meas measurableSet_Iio).inter (hφ'_meas measurableSet_Ioi))
  let v : α → ℝ := fun x ↦ if x ∈ E then uMax else u x
  have hv : IsBoxAdmissibleOn uMax S ν v :=
    (IsBoxAdmissibleOn.const ⟨huMax, le_rfl⟩).ite hE hu
  have hint : IntegrableOn (fun x ↦ φ x * (v x - u x)) S ν := hu.integrableOn_mul_sub hv hφ
  have hnonneg : 0 ≤ᵐ[ν.restrict S] fun x ↦ φ x * (v x - u x) := by
    filter_upwards [hu.1.ae_eq_mk, hφ.1.ae_eq_mk] with x hux hφx
    by_cases hxE : x ∈ E
    · have hu_lt : u x < uMax := by rw [hux]; exact hxE.2.1
      have hφ_pos : 0 < φ x := by rw [hφx]; exact hxE.2.2
      simp only [v, hxE, ↓reduceIte]
      exact mul_nonneg hφ_pos.le (sub_nonneg.mpr hu_lt.le)
    · simp only [v, hxE, ↓reduceIte, sub_self, mul_zero, Pi.zero_apply, le_refl]
  have hint_le : ∫ x in S, φ x * (v x - u x) ∂ν ≤ 0 := hvi v hv
  have hint_ge : 0 ≤ ∫ x in S, φ x * (v x - u x) ∂ν := setIntegral_nonneg_of_ae_restrict hnonneg
  have hzero : (fun x ↦ φ x * (v x - u x)) =ᵐ[ν.restrict S] 0 :=
    (setIntegral_eq_zero_iff_of_nonneg_ae hnonneg hint).mp (le_antisymm hint_le hint_ge)
  filter_upwards [ae_restrict_mem hS, hu.1.ae_eq_mk, hφ.1.ae_eq_mk, hzero]
    with x hxS hux hφx hx0 hlt
  by_contra! hφ_pos
  have hxE : x ∈ E := ⟨hxS, by dsimp only [u']; rw [← hux]; exact hlt,
    by dsimp only [φ']; rw [← hφx]; exact hφ_pos⟩
  have hmul : φ x * (uMax - u x) = 0 := by simpa [v, hxE] using hx0
  rcases mul_eq_zero.mp hmul with h0 | h0
  · linarith
  · linarith [sub_pos.mpr hlt]

/-- Helper deducing `0 ≤ φ x` almost everywhere on `S` where `0 < u x` from `0 ≤ uMax`,
`MeasurableSet S`, box admissibility, integrability of `φ`, and the box variational inequality. -/
theorem ae_nonneg_of_box_variational_pos (huMax : 0 ≤ uMax) (hS : MeasurableSet S)
    (hu : IsBoxAdmissibleOn uMax S ν u) (hφ : IntegrableOn φ S ν)
    (hvi : ∀ v : α → ℝ, IsBoxAdmissibleOn uMax S ν v → ∫ x in S, φ x * (v x - u x) ∂ν ≤ 0) :
    ∀ᵐ x ∂(ν.restrict S), 0 < u x → 0 ≤ φ x := by
  classical
  let u' : α → ℝ := hu.1.mk u
  let φ' : α → ℝ := hφ.1.mk φ
  have hu'_meas : Measurable u' := hu.1.stronglyMeasurable_mk.measurable
  have hφ'_meas : Measurable φ' := hφ.1.stronglyMeasurable_mk.measurable
  let E : Set α := S ∩ {x | 0 < u' x ∧ φ' x < 0}
  have hE : MeasurableSet E :=
    hS.inter ((hu'_meas measurableSet_Ioi).inter (hφ'_meas measurableSet_Iio))
  let v : α → ℝ := fun x ↦ if x ∈ E then 0 else u x
  have hv : IsBoxAdmissibleOn uMax S ν v := (isBoxAdmissibleOn_zero huMax).ite hE hu
  have hint : IntegrableOn (fun x ↦ φ x * (v x - u x)) S ν := hu.integrableOn_mul_sub hv hφ
  have hnonneg : 0 ≤ᵐ[ν.restrict S] fun x ↦ φ x * (v x - u x) := by
    filter_upwards [hu.1.ae_eq_mk, hφ.1.ae_eq_mk] with x hux hφx
    by_cases hxE : x ∈ E
    · have hu_pos : 0 < u x := by rw [hux]; exact hxE.2.1
      have hφ_neg : φ x < 0 := by rw [hφx]; exact hxE.2.2
      simp only [v, hxE, ↓reduceIte, zero_sub, mul_neg]
      exact neg_nonneg.mpr (mul_nonpos_of_nonpos_of_nonneg hφ_neg.le hu_pos.le)
    · simp only [v, hxE, ↓reduceIte, sub_self, mul_zero, Pi.zero_apply, le_refl]
  have hint_le : ∫ x in S, φ x * (v x - u x) ∂ν ≤ 0 := hvi v hv
  have hint_ge : 0 ≤ ∫ x in S, φ x * (v x - u x) ∂ν := setIntegral_nonneg_of_ae_restrict hnonneg
  have hzero : (fun x ↦ φ x * (v x - u x)) =ᵐ[ν.restrict S] 0 :=
    (setIntegral_eq_zero_iff_of_nonneg_ae hnonneg hint).mp (le_antisymm hint_le hint_ge)
  filter_upwards [ae_restrict_mem hS, hu.1.ae_eq_mk, hφ.1.ae_eq_mk, hzero]
    with x hxS hux hφx hx0 hpos
  by_contra! hφ_neg
  have hxE : x ∈ E := ⟨hxS, by dsimp only [u']; rw [← hux]; exact hpos,
    by dsimp only [φ']; rw [← hφx]; exact hφ_neg⟩
  have hmul : φ x * (0 - u x) = 0 := by simpa [v, hxE] using hx0
  rcases mul_eq_zero.mp hmul with h0 | h0
  · linarith
  · linarith [hpos]

/-- **Lower active-bound switching condition**: if `0 < uMax`, `MeasurableSet S`,
`IsBoxAdmissibleOn uMax S ν u`, `IntegrableOn φ S ν`, and
`∫ x in S, φ x * (v x - u x) ∂ν ≤ 0` for all box-admissible `v`, then `u x = 0 → φ x ≤ 0`
almost everywhere on `ν.restrict S`. -/
theorem ae_nonpos_of_box_variational_eq_zero (huMax : 0 < uMax) (hS : MeasurableSet S)
    (hu : IsBoxAdmissibleOn uMax S ν u) (hφ : IntegrableOn φ S ν)
    (hvi : ∀ v : α → ℝ, IsBoxAdmissibleOn uMax S ν v → ∫ x in S, φ x * (v x - u x) ∂ν ≤ 0) :
    ∀ᵐ x ∂(ν.restrict S), u x = 0 → φ x ≤ 0 := by
  filter_upwards [ae_nonpos_of_box_variational_lt_upper huMax.le hS hu hφ hvi] with x hx hu0
  exact hx (hu0 ▸ huMax)

/-- **Strict interior switching condition**: under the hypotheses of
`OptimalControl.ae_nonpos_of_box_variational_eq_zero`, `u x ∈ Set.Ioo 0 uMax → φ x = 0` almost
everywhere on `ν.restrict S`. -/
theorem ae_eq_zero_of_box_variational_mem_Ioo (huMax : 0 < uMax) (hS : MeasurableSet S)
    (hu : IsBoxAdmissibleOn uMax S ν u) (hφ : IntegrableOn φ S ν)
    (hvi : ∀ v : α → ℝ, IsBoxAdmissibleOn uMax S ν v → ∫ x in S, φ x * (v x - u x) ∂ν ≤ 0) :
    ∀ᵐ x ∂(ν.restrict S), u x ∈ Set.Ioo 0 uMax → φ x = 0 := by
  filter_upwards [ae_nonpos_of_box_variational_lt_upper huMax.le hS hu hφ hvi,
    ae_nonneg_of_box_variational_pos huMax.le hS hu hφ hvi] with x hle hge hx
  exact le_antisymm (hle hx.2) (hge hx.1)

/-- **Upper active-bound switching condition**: under the hypotheses of
`OptimalControl.ae_nonpos_of_box_variational_eq_zero`, `u x = uMax → 0 ≤ φ x` almost everywhere
on `ν.restrict S`. -/
theorem ae_nonneg_of_box_variational_eq_upper (huMax : 0 < uMax) (hS : MeasurableSet S)
    (hu : IsBoxAdmissibleOn uMax S ν u) (hφ : IntegrableOn φ S ν)
    (hvi : ∀ v : α → ℝ, IsBoxAdmissibleOn uMax S ν v → ∫ x in S, φ x * (v x - u x) ∂ν ≤ 0) :
    ∀ᵐ x ∂(ν.restrict S), u x = uMax → 0 ≤ φ x := by
  filter_upwards [ae_nonneg_of_box_variational_pos huMax.le hS hu hφ hvi] with x hx huU
  exact hx (huU ▸ huMax)

/-- **Three-regime almost-everywhere box variational switching theorem**: packages the lower
(`u = 0 → φ ≤ 0`), interior (`u ∈ Set.Ioo 0 uMax → φ = 0`), and upper (`u = uMax → 0 ≤ φ`)
almost-everywhere switching implications on `ν.restrict S`. -/
theorem box_variational_switching_ae (huMax : 0 < uMax) (hS : MeasurableSet S)
    (hu : IsBoxAdmissibleOn uMax S ν u) (hφ : IntegrableOn φ S ν)
    (hvi : ∀ v : α → ℝ, IsBoxAdmissibleOn uMax S ν v → ∫ x in S, φ x * (v x - u x) ∂ν ≤ 0) :
    (∀ᵐ x ∂(ν.restrict S), u x = 0 → φ x ≤ 0) ∧
      (∀ᵐ x ∂(ν.restrict S), u x ∈ Set.Ioo 0 uMax → φ x = 0) ∧
      (∀ᵐ x ∂(ν.restrict S), u x = uMax → 0 ≤ φ x) :=
  ⟨ae_nonpos_of_box_variational_eq_zero huMax hS hu hφ hvi,
    ae_eq_zero_of_box_variational_mem_Ioo huMax hS hu hφ hvi,
    ae_nonneg_of_box_variational_eq_upper huMax hS hu hφ hvi⟩

/-- **Sufficiency of the three-regime switching conditions**: if `u` is box-admissible on
`(S, ν)` and satisfies the three switching implications `(ν.restrict S)`-almost everywhere, then
`∫ x in S, φ x * (v x - u x) ∂ν ≤ 0` for every box-admissible `v`. -/
theorem box_variational_of_switching_ae (hu : IsBoxAdmissibleOn uMax S ν u)
    (h0 : ∀ᵐ x ∂(ν.restrict S), u x = 0 → φ x ≤ 0)
    (hIoo : ∀ᵐ x ∂(ν.restrict S), u x ∈ Set.Ioo 0 uMax → φ x = 0)
    (hU : ∀ᵐ x ∂(ν.restrict S), u x = uMax → 0 ≤ φ x) :
    ∀ v : α → ℝ, IsBoxAdmissibleOn uMax S ν v → ∫ x in S, φ x * (v x - u x) ∂ν ≤ 0 := by
  intro v hv
  refine setIntegral_nonpos_of_ae_restrict ?_
  filter_upwards [hu.2, hv.2, h0, hIoo, hU] with x hux hvx hx0 hxIoo hxU
  rcases eq_or_lt_of_le hux.1 with h0eq | h0lt
  · exact mul_nonpos_of_nonpos_of_nonneg (hx0 h0eq.symm) (sub_nonneg.mpr (h0eq ▸ hvx.1))
  · rcases eq_or_lt_of_le hux.2 with hUeq | hUlt
    · exact mul_nonpos_of_nonneg_of_nonpos (hxU hUeq) (sub_nonpos.mpr (hUeq ▸ hvx.2))
    · rw [hxIoo ⟨h0lt, hUlt⟩, zero_mul]
      rfl

/-- **Complete equivalence** between the global box variational inequality and the three-regime
almost-everywhere switching conditions when `0 < uMax`, `MeasurableSet S`,
`IsBoxAdmissibleOn uMax S ν u`, and `IntegrableOn φ S ν`. -/
theorem box_variational_iff_switching_ae (huMax : 0 < uMax) (hS : MeasurableSet S)
    (hu : IsBoxAdmissibleOn uMax S ν u) (hφ : IntegrableOn φ S ν) :
    (∀ v : α → ℝ, IsBoxAdmissibleOn uMax S ν v → ∫ x in S, φ x * (v x - u x) ∂ν ≤ 0) ↔
      (∀ᵐ x ∂(ν.restrict S), u x = 0 → φ x ≤ 0) ∧
        (∀ᵐ x ∂(ν.restrict S), u x ∈ Set.Ioo 0 uMax → φ x = 0) ∧
        (∀ᵐ x ∂(ν.restrict S), u x = uMax → 0 ≤ φ x) :=
  ⟨box_variational_switching_ae huMax hS hu hφ,
    fun ⟨h0, hIoo, hU⟩ ↦ box_variational_of_switching_ae hu h0 hIoo hU⟩

/-- Bang-bang lower determination: wherever `φ x < 0` holds, the box variational inequality forces
`u x = 0` almost everywhere on `S`. -/
theorem ae_eq_zero_of_box_variational_neg (huMax : 0 < uMax) (hS : MeasurableSet S)
    (hu : IsBoxAdmissibleOn uMax S ν u) (hφ : IntegrableOn φ S ν)
    (hvi : ∀ v : α → ℝ, IsBoxAdmissibleOn uMax S ν v → ∫ x in S, φ x * (v x - u x) ∂ν ≤ 0) :
    ∀ᵐ x ∂(ν.restrict S), φ x < 0 → u x = 0 := by
  obtain ⟨-, hIoo, hU⟩ := box_variational_switching_ae huMax hS hu hφ hvi
  filter_upwards [hu.2, hIoo, hU] with x hux hxIoo hxU hneg
  rcases eq_or_lt_of_le hux.1 with h0 | hpos
  · exact h0.symm
  · exfalso
    rcases eq_or_lt_of_le hux.2 with htop | hlt
    · linarith [hxU htop]
    · linarith [hxIoo ⟨hpos, hlt⟩]

/-- Bang-bang upper determination: wherever `0 < φ x` holds, the box variational inequality forces
`u x = uMax` almost everywhere on `S`. -/
theorem ae_eq_upper_of_box_variational_pos (huMax : 0 < uMax) (hS : MeasurableSet S)
    (hu : IsBoxAdmissibleOn uMax S ν u) (hφ : IntegrableOn φ S ν)
    (hvi : ∀ v : α → ℝ, IsBoxAdmissibleOn uMax S ν v → ∫ x in S, φ x * (v x - u x) ∂ν ≤ 0) :
    ∀ᵐ x ∂(ν.restrict S), 0 < φ x → u x = uMax := by
  obtain ⟨h0, hIoo, -⟩ := box_variational_switching_ae huMax hS hu hφ hvi
  filter_upwards [hu.2, h0, hIoo] with x hux hx0 hxIoo hpos
  rcases eq_or_lt_of_le hux.2 with htop | hlt
  · exact htop
  · exfalso
    rcases eq_or_lt_of_le hux.1 with hbot | hgt
    · linarith [hx0 hbot.symm]
    · linarith [hxIoo ⟨hgt, hlt⟩]

end GlobalSwitching

/-! ### 3. Local-Integrability Switching Variant on σ-Finite Measure Spaces -/

section LocalSwitching

variable {α : Type*} [MeasurableSpace α] {uMax : ℝ} {S : Set α} {ν : Measure α}
  {φ u : α → ℝ}

/-- **Local-integrability box variational switching theorem (set-integral form)**: when
`ν.restrict S` is `σ`-finite, `φ` is integrable on every finite-measure measurable `E ⊆ S`, and
the variational inequality holds on every finite-measure measurable `E ⊆ S` against `uMax`-box
admissible competitors `v` on `E`, the three switching conditions hold `(ν.restrict S)`-almost
everywhere. -/
theorem box_variational_switching_ae_of_local_setIntegral [SigmaFinite (ν.restrict S)]
    (huMax : 0 < uMax) (hS : MeasurableSet S) (hu : IsBoxAdmissibleOn uMax S ν u)
    (hφLoc : ∀ E ⊆ S, MeasurableSet E → ν E < ⊤ → IntegrableOn φ E ν)
    (hvi_loc : ∀ E ⊆ S, MeasurableSet E → ν E < ⊤ →
      ∀ v : α → ℝ, IsBoxAdmissibleOn uMax E ν v → ∫ x in E, φ x * (v x - u x) ∂ν ≤ 0) :
    (∀ᵐ x ∂(ν.restrict S), u x = 0 → φ x ≤ 0) ∧
      (∀ᵐ x ∂(ν.restrict S), u x ∈ Set.Ioo 0 uMax → φ x = 0) ∧
      (∀ᵐ x ∂(ν.restrict S), u x = uMax → 0 ≤ φ x) := by
  have h_all : ∀ᵐ x ∂(ν.restrict S),
      (u x = 0 → φ x ≤ 0) ∧ (u x ∈ Set.Ioo 0 uMax → φ x = 0) ∧ (u x = uMax → 0 ≤ φ x) := by
    refine ae_of_forall_measure_lt_top_ae_restrict (μ := ν.restrict S) _ fun T hT hνT ↦ ?_
    have hE_sub : T ∩ S ⊆ S := Set.inter_subset_right
    have hE_meas : MeasurableSet (T ∩ S) := hT.inter hS
    have hE_fin : ν (T ∩ S) < ⊤ := by rwa [← Measure.restrict_apply hT]
    obtain ⟨h0, hIoo, hU⟩ := box_variational_switching_ae huMax hE_meas (hu.mono hE_sub)
      (hφLoc _ hE_sub hE_meas hE_fin) (hvi_loc _ hE_sub hE_meas hE_fin)
    rw [Measure.restrict_restrict hT]
    filter_upwards [h0, hIoo, hU] with x hx0 hxIoo hxU
    exact ⟨hx0, hxIoo, hxU⟩
  exact ⟨h_all.mono fun _ h ↦ h.1, h_all.mono fun _ h ↦ h.2.1, h_all.mono fun _ h ↦ h.2.2⟩

/-- **Local-integrability box variational switching theorem**: when `ν.restrict S` is `σ`-finite,
`φ` is integrable on every finite-measure measurable `E ⊆ S`, and
`∫ x in S, φ x * (v x - u x) ∂ν ≤ 0` holds for every box-admissible `v` on `S` agreeing with `u`
outside a finite-measure measurable `E ⊆ S`, the three switching conditions hold
`(ν.restrict S)`-almost everywhere. -/
theorem box_variational_switching_ae_of_local [SigmaFinite (ν.restrict S)]
    (huMax : 0 < uMax) (hS : MeasurableSet S) (hu : IsBoxAdmissibleOn uMax S ν u)
    (hφLoc : ∀ E ⊆ S, MeasurableSet E → ν E < ⊤ → IntegrableOn φ E ν)
    (hvi_loc : ∀ E ⊆ S, MeasurableSet E → ν E < ⊤ →
      ∀ v : α → ℝ, IsBoxAdmissibleOn uMax S ν v → (∀ x, x ∉ E → v x = u x) →
        ∫ x in S, φ x * (v x - u x) ∂ν ≤ 0) :
    (∀ᵐ x ∂(ν.restrict S), u x = 0 → φ x ≤ 0) ∧
      (∀ᵐ x ∂(ν.restrict S), u x ∈ Set.Ioo 0 uMax → φ x = 0) ∧
      (∀ᵐ x ∂(ν.restrict S), u x = uMax → 0 ≤ φ x) := by
  classical
  refine box_variational_switching_ae_of_local_setIntegral huMax hS hu hφLoc
    fun E hES hE hνE w hw ↦ ?_
  let v : α → ℝ := E.piecewise w u
  have hv_adm : IsBoxAdmissibleOn uMax S ν v := by
    have hw_inter : IsBoxAdmissibleOn uMax (S ∩ E) ν w := by
      rwa [Set.inter_eq_self_of_subset_right hES]
    exact hw_inter.piecewise_restrict hE (hu.mono Set.sdiff_subset)
  have hv_out : ∀ x, x ∉ E → v x = u x := fun x hx ↦ Set.piecewise_eq_of_notMem _ _ _ hx
  have hint_eq : ∫ x in E, φ x * (w x - u x) ∂ν = ∫ x in S, φ x * (v x - u x) ∂ν := by
    calc ∫ x in E, φ x * (w x - u x) ∂ν
        = ∫ x in E, φ x * (v x - u x) ∂ν := setIntegral_congr_fun hE fun x hx ↦ by
            simp only [v, Set.piecewise_eq_of_mem _ _ _ hx]
      _ = ∫ x in S, φ x * (v x - u x) ∂ν :=
            (setIntegral_eq_of_subset_of_forall_sdiff_eq_zero hS hES fun x hx ↦ by
              rw [hv_out x hx.2, sub_self, mul_zero]).symm
  rw [hint_eq]
  exact hvi_loc E hES hE hνE v hv_adm hv_out

end LocalSwitching

/-! ### 4. Continuous Topological Specialization on Open Sets -/

section ContinuousSwitching

variable {α : Type*} [TopologicalSpace α] [MeasurableSpace α] [OpensMeasurableSpace α]
  {uMax : ℝ} {S : Set α} {ν : Measure α} {φ u : α → ℝ}

private lemma exists_mem_of_open_mem_ae {U : Set α} (hU : IsOpen U) [ν.IsOpenPosMeasure]
    (hUS : U ⊆ S) (hx : ∃ x, x ∈ U) {P : α → Prop} (hP : ∀ᵐ y ∂(ν.restrict S), P y) :
    ∃ y ∈ U, P y := by
  have hne : U.Nonempty := hx
  have hpos : 0 < (ν.restrict S) U := by
    rw [Measure.restrict_apply hU.measurableSet, Set.inter_eq_self_of_subset_left hUS]
    exact hU.measure_pos ν hne
  have hP_U : ∀ᵐ y ∂(ν.restrict S), y ∈ U → P y := hP.mono fun _ hy _ ↦ hy
  have hnot : ¬ ∀ᵐ y ∂(ν.restrict S), y ∉ U := by
    intro h0
    have hz : (ν.restrict S) U = 0 := by rwa [measure_eq_zero_iff_ae_notMem]
    exact hpos.ne' hz
  by_contra! hall
  exact hnot (hP_U.mono fun y hy hyU ↦ hall y hyU (hy hyU))

/-- **Topological upgrade for continuous controls and switching multipliers**: on an open set `S`
with open-positive measure `ν`, if `u` and `φ` are continuous on `S`, `u x ∈ Set.Icc 0 uMax` holds
`(ν.restrict S)`-almost everywhere, and the three switching implications hold
`(ν.restrict S)`-almost everywhere, then `u x ∈ Set.Icc 0 uMax` and all three switching implications
hold pointwise at every `x ∈ S`. -/
theorem box_variational_switching_continuousOn
    (hS : IsOpen S) [ν.IsOpenPosMeasure]
    (hu_cont : ContinuousOn u S) (hφCont : ContinuousOn φ S)
    (hu_mem : ∀ᵐ x ∂(ν.restrict S), u x ∈ Set.Icc 0 uMax)
    (hswitch : (∀ᵐ x ∂(ν.restrict S), u x = 0 → φ x ≤ 0) ∧
      (∀ᵐ x ∂(ν.restrict S), u x ∈ Set.Ioo 0 uMax → φ x = 0) ∧
      (∀ᵐ x ∂(ν.restrict S), u x = uMax → 0 ≤ φ x)) :
    (∀ x ∈ S, u x ∈ Set.Icc 0 uMax) ∧
      (∀ x ∈ S, u x = 0 → φ x ≤ 0) ∧
      (∀ x ∈ S, u x ∈ Set.Ioo 0 uMax → φ x = 0) ∧
      (∀ x ∈ S, u x = uMax → 0 ≤ φ x) := by
  obtain ⟨h0, hIoo, hU⟩ := hswitch
  have hu_all : ∀ x ∈ S, u x ∈ Set.Icc 0 uMax := by
    intro x hx
    constructor
    · by_contra! hlt
      let U : Set α := S ∩ u ⁻¹' Set.Iio 0
      have hU_open : IsOpen U := hu_cont.isOpen_inter_preimage hS isOpen_Iio
      obtain ⟨y, hyU, hy_mem⟩ :=
        exists_mem_of_open_mem_ae hU_open Set.inter_subset_left ⟨x, hx, hlt⟩ hu_mem
      exact absurd hy_mem.1 (not_le.mpr hyU.2)
    · by_contra! hgt
      let U : Set α := S ∩ u ⁻¹' Set.Ioi uMax
      have hU_open : IsOpen U := hu_cont.isOpen_inter_preimage hS isOpen_Ioi
      obtain ⟨y, hyU, hy_mem⟩ :=
        exists_mem_of_open_mem_ae hU_open Set.inter_subset_left ⟨x, hx, hgt⟩ hu_mem
      exact absurd hy_mem.2 (not_le.mpr hyU.2)
  refine ⟨hu_all, ?_, ?_, ?_⟩
  · intro x hx hu0
    by_contra! hφ_pos
    rcases lt_trichotomy uMax 0 with huMax_neg | rfl | huMax_pos
    · exact absurd (hu_all x hx).2 (not_le.mpr (hu0 ▸ huMax_neg))
    · let U : Set α := S ∩ φ ⁻¹' Set.Ioi 0
      have hU_open : IsOpen U := hφCont.isOpen_inter_preimage hS isOpen_Ioi
      obtain ⟨y, hyU, hy_mem, hy0⟩ := exists_mem_of_open_mem_ae hU_open Set.inter_subset_left
        ⟨x, hx, hφ_pos⟩ (hu_mem.and h0)
      have hy_eq0 : u y = 0 := le_antisymm hy_mem.2 hy_mem.1
      exact absurd (hy0 hy_eq0) (not_le.mpr hyU.2)
    · let U : Set α := (S ∩ u ⁻¹' Set.Iio uMax) ∩ (S ∩ φ ⁻¹' Set.Ioi 0)
      have hU_open : IsOpen U :=
        (hu_cont.isOpen_inter_preimage hS isOpen_Iio).inter
          (hφCont.isOpen_inter_preimage hS isOpen_Ioi)
      have hUS : U ⊆ S := Set.inter_subset_left.trans Set.inter_subset_left
      have hxU : x ∈ U := ⟨⟨hx, by simpa [hu0] using huMax_pos⟩, ⟨hx, hφ_pos⟩⟩
      obtain ⟨y, hyU, hy_mem, hy0, hyIoo⟩ :=
        exists_mem_of_open_mem_ae hU_open hUS ⟨x, hxU⟩ (hu_mem.and (h0.and hIoo))
      rcases eq_or_lt_of_le hy_mem.1 with hbot | hpos
      · exact absurd (hy0 hbot.symm) (not_le.mpr hyU.2.2)
      · exact absurd (hyIoo ⟨hpos, hyU.1.2⟩).le (not_le.mpr hyU.2.2)
  · intro x hx hxIoo
    by_contra hφ_ne
    let U : Set α := (S ∩ u ⁻¹' Set.Ioo 0 uMax) ∩ (S ∩ φ ⁻¹' ({0} : Set ℝ)ᶜ)
    have hU_open : IsOpen U :=
      (hu_cont.isOpen_inter_preimage hS isOpen_Ioo).inter
        (hφCont.isOpen_inter_preimage hS isClosed_singleton.isOpen_compl)
    have hUS : U ⊆ S := Set.inter_subset_left.trans Set.inter_subset_left
    obtain ⟨y, hyU, hyIoo⟩ := exists_mem_of_open_mem_ae hU_open hUS
      ⟨x, ⟨hx, hxIoo⟩, ⟨hx, hφ_ne⟩⟩ hIoo
    exact hyU.2.2 (hyIoo hyU.1.2)
  · intro x hx huU
    by_contra! hφ_neg
    rcases lt_trichotomy uMax 0 with huMax_neg | rfl | huMax_pos
    · exact absurd (hu_all x hx).1 (not_le.mpr (huU ▸ huMax_neg))
    · let U : Set α := S ∩ φ ⁻¹' Set.Iio 0
      have hU_open : IsOpen U := hφCont.isOpen_inter_preimage hS isOpen_Iio
      obtain ⟨y, hyU, hy_mem, hyU_impl⟩ := exists_mem_of_open_mem_ae hU_open Set.inter_subset_left
        ⟨x, hx, hφ_neg⟩ (hu_mem.and hU)
      have hy_eq0 : u y = 0 := le_antisymm hy_mem.2 hy_mem.1
      exact absurd (hyU_impl hy_eq0) (not_le.mpr hyU.2)
    · let U : Set α := (S ∩ u ⁻¹' Set.Ioi 0) ∩ (S ∩ φ ⁻¹' Set.Iio 0)
      have hU_open : IsOpen U :=
        (hu_cont.isOpen_inter_preimage hS isOpen_Ioi).inter
          (hφCont.isOpen_inter_preimage hS isOpen_Iio)
      have hUS : U ⊆ S := Set.inter_subset_left.trans Set.inter_subset_left
      have hxU : x ∈ U := ⟨⟨hx, by simpa [huU] using huMax_pos⟩, ⟨hx, hφ_neg⟩⟩
      obtain ⟨y, hyU, hy_mem, hyIoo, hyU_impl⟩ :=
        exists_mem_of_open_mem_ae hU_open hUS ⟨x, hxU⟩ (hu_mem.and (hIoo.and hU))
      rcases eq_or_lt_of_le hy_mem.2 with htop | hlt
      · exact absurd (hyU_impl htop) (not_le.mpr hyU.2.2)
      · exact absurd (hyIoo ⟨hyU.1.2, hlt⟩).ge (not_le.mpr hyU.2.2)

/-- Direct continuous-data variational switching corollary on an open set `S` under global
integrability `IntegrableOn φ S ν`. -/
theorem box_variational_switching_continuousOn_of_vi
    (huMax : 0 < uMax) (hS : IsOpen S) [ν.IsOpenPosMeasure]
    (hu_cont : ContinuousOn u S) (hφCont : ContinuousOn φ S)
    (hu : IsBoxAdmissibleOn uMax S ν u) (hφ : IntegrableOn φ S ν)
    (hvi : ∀ v : α → ℝ, IsBoxAdmissibleOn uMax S ν v → ∫ x in S, φ x * (v x - u x) ∂ν ≤ 0) :
    (∀ x ∈ S, u x ∈ Set.Icc 0 uMax) ∧
      (∀ x ∈ S, u x = 0 → φ x ≤ 0) ∧
      (∀ x ∈ S, u x ∈ Set.Ioo 0 uMax → φ x = 0) ∧
      (∀ x ∈ S, u x = uMax → 0 ≤ φ x) :=
  box_variational_switching_continuousOn hS hu_cont hφCont hu.ae_mem_Icc
    (box_variational_switching_ae huMax hS.measurableSet hu hφ hvi)

/-- Direct continuous-data variational switching corollary on an open set `S` under `σ`-finite
local integrability and finite-measure variational testing. -/
theorem box_variational_switching_continuousOn_of_local [SigmaFinite (ν.restrict S)]
    (huMax : 0 < uMax) (hS : IsOpen S) [ν.IsOpenPosMeasure]
    (hu_cont : ContinuousOn u S) (hφCont : ContinuousOn φ S)
    (hu : IsBoxAdmissibleOn uMax S ν u)
    (hφLoc : ∀ E ⊆ S, MeasurableSet E → ν E < ⊤ → IntegrableOn φ E ν)
    (hvi_loc : ∀ E ⊆ S, MeasurableSet E → ν E < ⊤ →
      ∀ v : α → ℝ, IsBoxAdmissibleOn uMax S ν v → (∀ x, x ∉ E → v x = u x) →
        ∫ x in S, φ x * (v x - u x) ∂ν ≤ 0) :
    (∀ x ∈ S, u x ∈ Set.Icc 0 uMax) ∧
      (∀ x ∈ S, u x = 0 → φ x ≤ 0) ∧
      (∀ x ∈ S, u x ∈ Set.Ioo 0 uMax → φ x = 0) ∧
      (∀ x ∈ S, u x = uMax → 0 ≤ φ x) :=
  box_variational_switching_continuousOn hS hu_cont hφCont hu.ae_mem_Icc
    (box_variational_switching_ae_of_local huMax hS.measurableSet hu hφLoc hvi_loc)

end ContinuousSwitching

end OptimalControl
