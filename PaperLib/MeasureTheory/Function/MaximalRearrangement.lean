module

public import TauCeti.MeasureTheory.Function.DecreasingRearrangement

import TauCeti.Analysis.SpecialFunctions.Pow.Integral
import TauCeti.MeasureTheory.Integral.Average.ChangeOfVariables
import TauCeti.MeasureTheory.Integral.MinkowskiIntegral

/-!
# Maximal Rearrangements, Submajorization, Chong–Rice Duality, and Hardy's Inequality

For an arbitrary measure `μ` on a measurable space `α` and a function `f : α → ℝ≥0∞`, Hardy and
Littlewood's maximal rearrangement `μ.maximalRearrangement f : ℝ → ℝ≥0∞` averages the decreasing
rearrangement `μ.decreasingRearrangement f` over initial intervals `(0, t]`:

* `μ.maximalRearrangement f t = essSup f μ` for `t ≤ 0`;
* for `0 < t`, `μ.maximalRearrangement f t` equals
  `(ENNReal.ofReal t)⁻¹ * ∫⁻ s in Set.Ioc 0 t, μ.decreasingRearrangement f s`.

Whereas `μ.decreasingRearrangement` can fail pointwise subadditivity at individual points `t > 0`
(for instance for disjoint singleton indicators on `Fin 2` under counting measure), passing to
cumulative integrals over `(0, t]` and to `μ.maximalRearrangement` restores exact subadditivity for
`μ`-almost everywhere measurable functions via Peetre's level-truncation variational formula
`∫⁻ s in Set.Ioc 0 t, f* s = ⨅ c, (∫⁻ x, (f x - c) ∂μ + ENNReal.ofReal t * c)`
with exact attainment at `c = μ.decreasingRearrangement f t`.

Building on `TauCeti.MeasureTheory.Function.DecreasingRearrangement` and
`TauCeti.MeasureTheory.Integral.MinkowskiIntegral`, this module develops:

1. **Maximal rearrangement calculus**: the unconditional cumulative product identity
   `ENNReal.ofReal t * μ.maximalRearrangement f t` equal to
   `∫⁻ s in Set.Ioc 0 t, μ.decreasingRearrangement f s`,
   pointwise dominance `μ.decreasingRearrangement f t ≤ μ.maximalRearrangement f t ≤ essSup f μ`,
   antotonicity, Borel measurability, right-hand convergence to `essSup f μ` as `t ↓ 0`,
   almost-everywhere monotonicity and congruence, scalar homogeneity, indicator evaluation, failure
   of pointwise subadditivity for `μ.decreasingRearrangement` on `Fin 2`, and exact subadditivity
   of cumulative and maximal rearrangements (both for `ℝ≥0∞`-valued functions and for extended
   norms of mappings into seminormed groups).
2. **Rescaled representation and Hardy's averaging inequality**: the dilation representation
   `μ.maximalRearrangement f t = ∫⁻ u in Set.Ioo 0 1, μ.decreasingRearrangement f (u * t)` (`0 < t`)
   and Hardy's `Lᵖ` averaging inequality (`1 < p`) with constant `p / (p - 1)`, proved via
   Minkowski's integral inequality (`TauCeti.lintegral_Lp_lintegral_le`) and Lebesgue dilation on
   `(0, ∞)` without any finiteness or `σ`-finiteness hypothesis on `μ`.
3. **Hardy–Littlewood–Pólya submajorization and Chong–Rice level-truncation duality**: the
   cross-space submajorization preorder `MeasureTheory.Submajorizes f μ g ν`, its equivalence with
   pointwise dominance of maximal rearrangements on `(0, ∞)`, its equivalence for almost-everywhere
   measurable functions with the level-truncation inequalities
   `∀ c : ℝ≥0∞, ∫⁻ x, (f x - c) ∂μ ≤ ∫⁻ y, (g y - c) ∂ν`, and nontrivial positive and negative
   witnesses on `Fin 2` under counting measure demonstrating strict asymmetry.

## Main declarations

* `MeasureTheory.Measure.maximalRearrangement`: Hardy–Littlewood maximal rearrangement `f**`.
* `MeasureTheory.Measure.ofReal_mul_maximalRearrangement`:
  `ENNReal.ofReal t * μ.maximalRearrangement f t` equals
  `∫⁻ s in Set.Ioc 0 t, μ.decreasingRearrangement f s` for every `t : ℝ`.
* `MeasureTheory.Measure.decreasingRearrangement_le_maximalRearrangement`,
  `MeasureTheory.Measure.maximalRearrangement_le_essSup`:
  `μ.decreasingRearrangement f t ≤ μ.maximalRearrangement f t ≤ essSup f μ`.
* `MeasureTheory.Measure.antitone_maximalRearrangement`,
  `MeasureTheory.Measure.measurable_maximalRearrangement`,
  `MeasureTheory.Measure.tendsto_maximalRearrangement_nhdsGT_zero`: antotonicity, Borel
  measurability, and convergence to `essSup f μ` as `t ↓ 0`.
* `MeasureTheory.Measure.maximalRearrangement_mono_ae`,
  `MeasureTheory.Measure.maximalRearrangement_mono`,
  `MeasureTheory.Measure.maximalRearrangement_congr_ae`,
  `MeasureTheory.Measure.maximalRearrangement_const_mul`,
  `MeasureTheory.Measure.maximalRearrangement_zero_fun`,
  `MeasureTheory.Measure.maximalRearrangement_indicator`: dependence on the function and explicit
  evaluations.
* `MeasureTheory.Measure.decreasingRearrangement_count_fin_two_lt_add`,
  `MeasureTheory.Measure.exists_decreasingRearrangement_add_gt`: failure of pointwise subadditivity
  for `μ.decreasingRearrangement` on `Fin 2`.
* `MeasureTheory.Measure.maximalRearrangement_add_le`,
  `MeasureTheory.Measure.maximalRearrangement_enorm_add_le`: exact subadditivity of maximal
  rearrangements (via `MeasureTheory.Measure.integratedDecreasingRearrangement_add_le`).
* `MeasureTheory.Measure.maximalRearrangement_eq_lintegral_Ioo_zero_one`,
  `MeasureTheory.Measure.lintegral_rpow_maximalRearrangement_le`,
  `MeasureTheory.Measure.lintegral_rpow_maximalRearrangement_le_of_aemeasurable`: rescaled `(0, 1)`
  representation and Hardy's `Lᵖ` averaging inequality for `1 < p`.
* `MeasureTheory.Submajorizes`, `MeasureTheory.submajorizes_iff_maximalRearrangement_le`,
  `MeasureTheory.submajorizes_iff_forall_lintegral_sub_le`: Hardy–Littlewood–Pólya submajorization
  and Chong–Rice level-truncation duality, together with `Fin 2` non-vacuity and asymmetry
  witnesses `MeasureTheory.submajorizes_const_one_indicator_two_count` and
  `MeasureTheory.not_submajorizes_indicator_two_const_one_count`.
-/

public noncomputable section

open Filter Set Topology
open scoped ENNReal

namespace MeasureTheory.Measure

section Basic

variable {α : Type*} [MeasurableSpace α] (μ : Measure α) {f g : α → ℝ≥0∞} {t : ℝ}

/-- The **maximal rearrangement** `f**` of `f : α → ℝ≥0∞` with respect to a measure `μ` on `α`,
defined as `essSup f μ` for `t ≤ 0` and as the average
`(ENNReal.ofReal t)⁻¹ * ∫⁻ s in Set.Ioc 0 t, μ.decreasingRearrangement f s` for `0 < t`. -/
def maximalRearrangement (f : α → ℝ≥0∞) (t : ℝ) : ℝ≥0∞ :=
  if t ≤ 0 then essSup f μ
  else (ENNReal.ofReal t)⁻¹ * ∫⁻ s in Ioc 0 t, μ.decreasingRearrangement f s

/-- Definitional unfolding of `MeasureTheory.Measure.maximalRearrangement`. -/
theorem maximalRearrangement_def (f : α → ℝ≥0∞) (t : ℝ) :
    μ.maximalRearrangement f t =
      if t ≤ 0 then essSup f μ
      else (ENNReal.ofReal t)⁻¹ * ∫⁻ s in Ioc 0 t, μ.decreasingRearrangement f s :=
  (rfl)

/-- At nonpositive arguments, the maximal rearrangement equals the essential supremum of `f`. -/
theorem maximalRearrangement_of_nonpos (f : α → ℝ≥0∞) (ht : t ≤ 0) :
    μ.maximalRearrangement f t = essSup f μ :=
  ite_eq_left_iff.2 fun h ↦ (h ht).elim

/-- At `0`, the maximal rearrangement equals the essential supremum of `f`. -/
@[simp]
theorem maximalRearrangement_zero (f : α → ℝ≥0∞) :
    μ.maximalRearrangement f 0 = essSup f μ :=
  μ.maximalRearrangement_of_nonpos f le_rfl

/-- At strictly positive arguments, the maximal rearrangement is the average of the decreasing
rearrangement over `(0, t]`. -/
theorem maximalRearrangement_of_pos (f : α → ℝ≥0∞) (ht : 0 < t) :
    μ.maximalRearrangement f t =
      (ENNReal.ofReal t)⁻¹ * ∫⁻ s in Ioc 0 t, μ.decreasingRearrangement f s :=
  ite_eq_right_iff.2 fun h ↦ (ht.not_ge h).elim

/-- Multiplying the maximal rearrangement at any `t : ℝ` by `ENNReal.ofReal t` recovers the
cumulative integral of the decreasing rearrangement over `(0, t]`. -/
theorem ofReal_mul_maximalRearrangement (f : α → ℝ≥0∞) (t : ℝ) :
    ENNReal.ofReal t * μ.maximalRearrangement f t =
      ∫⁻ s in Ioc 0 t, μ.decreasingRearrangement f s := by
  rcases le_or_gt t 0 with ht | ht
  · rw [ENNReal.ofReal_of_nonpos ht, zero_mul, Ioc_eq_empty_of_le ht, Measure.restrict_empty,
      lintegral_zero_measure]
  · rw [μ.maximalRearrangement_of_pos f ht, ← mul_assoc,
      ENNReal.mul_inv_cancel (ENNReal.ofReal_pos.2 ht).ne' ENNReal.ofReal_ne_top, one_mul]

/-- The maximal rearrangement dominates the decreasing rearrangement pointwise at every `t : ℝ`. -/
theorem decreasingRearrangement_le_maximalRearrangement (f : α → ℝ≥0∞) (t : ℝ) :
    μ.decreasingRearrangement f t ≤ μ.maximalRearrangement f t := by
  rcases le_or_gt t 0 with ht | ht
  · rw [μ.decreasingRearrangement_of_nonpos f ht, μ.maximalRearrangement_of_nonpos f ht]
  · rw [μ.maximalRearrangement_of_pos f ht]
    have hconst : ENNReal.ofReal t * μ.decreasingRearrangement f t ≤
        ∫⁻ s in Ioc 0 t, μ.decreasingRearrangement f s := by
      calc ENNReal.ofReal t * μ.decreasingRearrangement f t
          = ∫⁻ _ in Ioc 0 t, μ.decreasingRearrangement f t := by
            rw [setLIntegral_const, Real.volume_Ioc, sub_zero, mul_comm]
        _ ≤ ∫⁻ s in Ioc 0 t, μ.decreasingRearrangement f s :=
            setLIntegral_mono (μ.measurable_decreasingRearrangement f) fun s hs ↦
              μ.antitone_decreasingRearrangement f hs.2
    calc μ.decreasingRearrangement f t
        = (ENNReal.ofReal t)⁻¹ * (ENNReal.ofReal t * μ.decreasingRearrangement f t) := by
          rw [← mul_assoc,
            ENNReal.inv_mul_cancel (ENNReal.ofReal_pos.2 ht).ne' ENNReal.ofReal_ne_top, one_mul]
      _ ≤ (ENNReal.ofReal t)⁻¹ * ∫⁻ s in Ioc 0 t, μ.decreasingRearrangement f s :=
          mul_le_mul_right hconst _

/-- The maximal rearrangement never exceeds the essential supremum of `f`. -/
theorem maximalRearrangement_le_essSup (f : α → ℝ≥0∞) (t : ℝ) :
    μ.maximalRearrangement f t ≤ essSup f μ := by
  rcases le_or_gt t 0 with ht | ht
  · exact (μ.maximalRearrangement_of_nonpos f ht).le
  · rw [μ.maximalRearrangement_of_pos f ht]
    have hconst : ∫⁻ s in Ioc 0 t, μ.decreasingRearrangement f s ≤
        ENNReal.ofReal t * essSup f μ := by
      calc ∫⁻ s in Ioc 0 t, μ.decreasingRearrangement f s
          ≤ ∫⁻ _ in Ioc 0 t, essSup f μ :=
            lintegral_mono fun s ↦ μ.decreasingRearrangement_le_essSup f s
        _ = ENNReal.ofReal t * essSup f μ := by
            rw [setLIntegral_const, Real.volume_Ioc, sub_zero, mul_comm]
    calc (ENNReal.ofReal t)⁻¹ * ∫⁻ s in Ioc 0 t, μ.decreasingRearrangement f s
        ≤ (ENNReal.ofReal t)⁻¹ * (ENNReal.ofReal t * essSup f μ) :=
          mul_le_mul_right hconst _
      _ = essSup f μ := by
          rw [← mul_assoc,
            ENNReal.inv_mul_cancel (ENNReal.ofReal_pos.2 ht).ne' ENNReal.ofReal_ne_top, one_mul]

/-- The maximal rearrangement `t ↦ μ.maximalRearrangement f t` is antitone on `ℝ`. -/
theorem antitone_maximalRearrangement (f : α → ℝ≥0∞) :
    Antitone (μ.maximalRearrangement f) := by
  intro t₁ t₂ hle
  rcases le_or_gt t₁ 0 with ht₁ | ht₁
  · rw [μ.maximalRearrangement_of_nonpos f ht₁]
    exact μ.maximalRearrangement_le_essSup f t₂
  · have ht₂ : 0 < t₂ := ht₁.trans_le hle
    have hsplit : ∫⁻ s in Ioc 0 t₂, μ.decreasingRearrangement f s ≤
        ENNReal.ofReal t₂ * μ.maximalRearrangement f t₁ := by
      calc ∫⁻ s in Ioc 0 t₂, μ.decreasingRearrangement f s
          = (∫⁻ s in Ioc 0 t₁, μ.decreasingRearrangement f s) +
              ∫⁻ s in Ioc t₁ t₂, μ.decreasingRearrangement f s := by
            rw [← lintegral_union measurableSet_Ioc (Ioc_disjoint_Ioc_of_le le_rfl),
              Ioc_union_Ioc_eq_Ioc ht₁.le hle]
        _ ≤ ENNReal.ofReal t₁ * μ.maximalRearrangement f t₁ +
              ENNReal.ofReal (t₂ - t₁) * μ.maximalRearrangement f t₁ := by
            rw [μ.ofReal_mul_maximalRearrangement f t₁]
            gcongr
            calc ∫⁻ s in Ioc t₁ t₂, μ.decreasingRearrangement f s
                ≤ ∫⁻ _ in Ioc t₁ t₂, μ.maximalRearrangement f t₁ :=
                  setLIntegral_mono measurable_const fun s hs ↦
                    (μ.antitone_decreasingRearrangement f hs.1.le).trans
                      (μ.decreasingRearrangement_le_maximalRearrangement f t₁)
              _ = ENNReal.ofReal (t₂ - t₁) * μ.maximalRearrangement f t₁ := by
                  rw [setLIntegral_const, Real.volume_Ioc, mul_comm]
        _ = ENNReal.ofReal t₂ * μ.maximalRearrangement f t₁ := by
            rw [← add_mul, ← ENNReal.ofReal_add ht₁.le (sub_nonneg.2 hle), add_sub_cancel]
    rw [μ.maximalRearrangement_of_pos f ht₂]
    calc (ENNReal.ofReal t₂)⁻¹ * ∫⁻ s in Ioc 0 t₂, μ.decreasingRearrangement f s
        ≤ (ENNReal.ofReal t₂)⁻¹ * (ENNReal.ofReal t₂ * μ.maximalRearrangement f t₁) :=
          mul_le_mul_right hsplit _
      _ = μ.maximalRearrangement f t₁ := by
          rw [← mul_assoc,
            ENNReal.inv_mul_cancel (ENNReal.ofReal_pos.2 ht₂).ne' ENNReal.ofReal_ne_top, one_mul]

/-- The maximal rearrangement `t ↦ μ.maximalRearrangement f t` is Borel measurable on `ℝ`. -/
@[fun_prop]
theorem measurable_maximalRearrangement (f : α → ℝ≥0∞) :
    Measurable (μ.maximalRearrangement f) :=
  (μ.antitone_maximalRearrangement f).measurable

/-- As `t ↓ 0`, the maximal rearrangement converges to the essential supremum `essSup f μ`. -/
theorem tendsto_maximalRearrangement_nhdsGT_zero (f : α → ℝ≥0∞) :
    Tendsto (μ.maximalRearrangement f) (𝓝[>] 0) (𝓝 (essSup f μ)) :=
  tendsto_of_tendsto_of_tendsto_of_le_of_le
    (μ.tendsto_decreasingRearrangement_nhdsGT_zero f)
    tendsto_const_nhds
    (μ.decreasingRearrangement_le_maximalRearrangement f)
    (μ.maximalRearrangement_le_essSup f)

/-- Almost-everywhere monotonicity of the maximal rearrangement. -/
theorem maximalRearrangement_mono_ae {f g : α → ℝ≥0∞} (h : f ≤ᵐ[μ] g) :
    μ.maximalRearrangement f ≤ μ.maximalRearrangement g := fun t ↦ by
  rcases le_or_gt t 0 with ht | ht
  · rw [μ.maximalRearrangement_of_nonpos f ht, μ.maximalRearrangement_of_nonpos g ht]
    exact essSup_mono_ae h
  · rw [μ.maximalRearrangement_of_pos f ht, μ.maximalRearrangement_of_pos g ht]
    exact mul_le_mul_right (lintegral_mono fun s ↦ μ.decreasingRearrangement_mono_ae h s) _

/-- Pointwise monotonicity of the maximal rearrangement. -/
theorem maximalRearrangement_mono {f g : α → ℝ≥0∞} (h : f ≤ g) :
    μ.maximalRearrangement f ≤ μ.maximalRearrangement g :=
  μ.maximalRearrangement_mono_ae (ae_of_all _ h)

/-- Almost-everywhere congruence invariance of the maximal rearrangement. -/
theorem maximalRearrangement_congr_ae {f g : α → ℝ≥0∞} (h : f =ᵐ[μ] g) :
    μ.maximalRearrangement f = μ.maximalRearrangement g :=
  (μ.maximalRearrangement_mono_ae h.le).antisymm (μ.maximalRearrangement_mono_ae h.symm.le)

/-- Multiplication by a nonnegative extended real constant commutes with the maximal
rearrangement. -/
theorem maximalRearrangement_const_mul (f : α → ℝ≥0∞) (a : ℝ≥0∞) (t : ℝ) :
    μ.maximalRearrangement (fun x ↦ a * f x) t = a * μ.maximalRearrangement f t := by
  rcases le_or_gt t 0 with ht | ht
  · rw [μ.maximalRearrangement_of_nonpos _ ht, μ.maximalRearrangement_of_nonpos _ ht,
      ENNReal.essSup_const_mul]
  · rw [μ.maximalRearrangement_of_pos _ ht, μ.maximalRearrangement_of_pos _ ht]
    simp_rw [μ.decreasingRearrangement_const_mul]
    rw [lintegral_const_mul _ (μ.measurable_decreasingRearrangement f), mul_left_comm]

/-- The maximal rearrangement of the zero function vanishes identically. -/
@[simp]
theorem maximalRearrangement_zero_fun (t : ℝ) :
    μ.maximalRearrangement (0 : α → ℝ≥0∞) t = 0 := by
  have hzero : (0 : α → ℝ≥0∞) = fun _ ↦ 0 * (0 : ℝ≥0∞) := by ext; simp
  rw [hzero, μ.maximalRearrangement_const_mul, zero_mul]

/-- Explicit formula for the maximal rearrangement of a constant multiple of an indicator
`A.indicator (fun _ ↦ c)`: at `t ≤ 0` it equals `0` if `μ A = 0` and `c` otherwise, while at
`0 < t` it equals `(ENNReal.ofReal t)⁻¹ * (min (ENNReal.ofReal t) (μ A) * c)`. -/
theorem maximalRearrangement_indicator (A : Set α) (c : ℝ≥0∞) (t : ℝ) :
    μ.maximalRearrangement (A.indicator fun _ ↦ c) t =
      if t ≤ 0 then (if μ A = 0 then 0 else c)
      else (ENNReal.ofReal t)⁻¹ * (min (ENNReal.ofReal t) (μ A) * c) := by
  rcases le_or_gt t 0 with ht | ht
  · rw [ite_eq_left_iff.2 fun h ↦ (h ht).elim, μ.maximalRearrangement_of_nonpos _ ht,
      ← μ.decreasingRearrangement_of_nonpos _ ht, μ.decreasingRearrangement_indicator,
      ENNReal.ofReal_of_nonpos ht]
    rcases eq_or_ne (μ A) 0 with h0 | h0
    · simp [h0]
    · simp [h0, pos_iff_ne_zero.2 h0]
  · rw [ite_eq_right_iff.2 fun h ↦ (ht.not_ge h).elim, μ.maximalRearrangement_of_pos _ ht]
    congr 1
    simp_rw [μ.decreasingRearrangement_indicator]
    rw [Measure.restrict_congr_set Ioo_ae_eq_Ioc.symm]
    rcases le_total (ENNReal.ofReal t) (μ A) with htA | hAt
    · have hmem : ∀ s ∈ Ioo 0 t, ENNReal.ofReal s < μ A := fun s hs ↦
        ((ENNReal.ofReal_lt_ofReal_iff ht).2 hs.2).trans_le htA
      rw [min_eq_left htA,
        setLIntegral_congr_fun measurableSet_Ioo fun s hs ↦
          ite_eq_left_iff.2 fun h ↦ (h (hmem s hs)).elim,
        setLIntegral_const, Real.volume_Ioo, sub_zero, mul_comm]
    · rcases eq_or_ne (μ A) 0 with h0 | h0
      · simp [h0]
      · have ha_ne : μ A ≠ ∞ := ne_top_of_le_ne_top ENNReal.ofReal_ne_top hAt
        set a := (μ A).toReal
        have ha_pos : 0 < a := ENNReal.toReal_pos h0 ha_ne
        have ha_eq : ENNReal.ofReal a = μ A := ENNReal.ofReal_toReal ha_ne
        have hat : a ≤ t := by
          rw [← ENNReal.ofReal_le_ofReal_iff ht.le, ha_eq]
          exact hAt
        have hsplit : Ioo 0 t = Ioo 0 a ∪ Ico a t := by
          ext s
          simp only [mem_Ioo, mem_union, mem_Ico]
          exact ⟨fun ⟨h0s, hst⟩ ↦ (lt_or_ge s a).imp (fun hsa ↦ ⟨h0s, hsa⟩) (fun has ↦ ⟨has, hst⟩),
            fun h ↦ h.elim (fun ⟨h0s, hsa⟩ ↦ ⟨h0s, hsa.trans_le hat⟩)
              (fun ⟨has, hst⟩ ↦ ⟨ha_pos.trans_le has, hst⟩)⟩
        have hdisj : Disjoint (Ioo 0 a) (Ico a t) :=
          Set.disjoint_left.2 fun _ hs₁ hs₂ ↦ hs₁.2.not_ge hs₂.1
        have hhead : ∫⁻ s in Ioo 0 a, (if ENNReal.ofReal s < μ A then c else 0) = μ A * c := by
          have hmem : ∀ s ∈ Ioo 0 a, ENNReal.ofReal s < μ A := fun s hs ↦ by
            rw [← ha_eq]
            exact (ENNReal.ofReal_lt_ofReal_iff ha_pos).2 hs.2
          rw [setLIntegral_congr_fun measurableSet_Ioo fun s hs ↦
              ite_eq_left_iff.2 fun h ↦ (h (hmem s hs)).elim,
            setLIntegral_const, Real.volume_Ioo, sub_zero, ha_eq, mul_comm]
        have htail : ∫⁻ s in Ico a t, (if ENNReal.ofReal s < μ A then c else 0) = 0 := by
          have hnmem : ∀ s ∈ Ico a t, ¬ ENNReal.ofReal s < μ A := fun s hs ↦ by
            rw [← ha_eq, not_lt]
            exact ENNReal.ofReal_le_ofReal hs.1
          rw [setLIntegral_congr_fun measurableSet_Ico fun s hs ↦
              ite_eq_right_iff.2 fun h ↦ (hnmem s hs h).elim,
            lintegral_zero]
        rw [min_eq_right hAt, hsplit, lintegral_union measurableSet_Ico hdisj, hhead, htail,
          add_zero]

end Basic

section SubadditivityFailure

/-- **Failure of pointwise subadditivity for the decreasing rearrangement.** On `Fin 2` equipped
with counting measure, the disjoint singleton indicators `f = ({0} : Set (Fin 2)).indicator 1` and
`g = ({1} : Set (Fin 2)).indicator 1` satisfy `f* 1 + g* 1 = 0 < 1 = (f + g)* 1`. -/
theorem decreasingRearrangement_count_fin_two_lt_add :
    let f : Fin 2 → ℝ≥0∞ := ({0} : Set (Fin 2)).indicator (fun _ ↦ 1)
    let g : Fin 2 → ℝ≥0∞ := ({1} : Set (Fin 2)).indicator (fun _ ↦ 1)
    Measure.count.decreasingRearrangement f 1 + Measure.count.decreasingRearrangement g 1 <
      Measure.count.decreasingRearrangement (f + g) 1 := by
  intro f g
  have hfg : f + g = (univ : Set (Fin 2)).indicator (fun _ ↦ (1 : ℝ≥0∞)) := by
    ext x
    fin_cases x <;> simp [f, g]
  have hf : f = ({0} : Set (Fin 2)).indicator (fun _ ↦ (1 : ℝ≥0∞)) := rfl
  have hg : g = ({1} : Set (Fin 2)).indicator (fun _ ↦ (1 : ℝ≥0∞)) := rfl
  have hcount_univ : Measure.count (univ : Set (Fin 2)) = 2 := by
    rw [Measure.count_univ]
    simp
  rw [hfg, hf, hg, Measure.decreasingRearrangement_indicator,
    Measure.decreasingRearrangement_indicator, Measure.decreasingRearrangement_indicator,
    Measure.count_singleton, Measure.count_singleton, hcount_univ]
  simp only [ENNReal.ofReal_one, lt_self_iff_false, ↓reduceIte, add_zero]
  norm_num

/-- Existential witness that the decreasing rearrangement is not pointwise subadditive at positive
arguments on a nontrivial finite measure space. -/
theorem exists_decreasingRearrangement_add_gt :
    ∃ (f g : Fin 2 → ℝ≥0∞) (t : ℝ), 0 < t ∧
      Measure.count.decreasingRearrangement f t + Measure.count.decreasingRearrangement g t <
        Measure.count.decreasingRearrangement (f + g) t :=
  ⟨({0} : Set (Fin 2)).indicator (fun _ ↦ 1), ({1} : Set (Fin 2)).indicator (fun _ ↦ 1), 1,
    one_pos, decreasingRearrangement_count_fin_two_lt_add⟩

end SubadditivityFailure

section Subadditivity

variable {α : Type*} [MeasurableSpace α] (μ : Measure α) {f g : α → ℝ≥0∞}

/-- **Exact pointwise subadditivity of the maximal rearrangement.** For `μ`-almost everywhere
measurable functions `f, g : α → ℝ≥0∞` and every `t : ℝ`,
`μ.maximalRearrangement (f + g) t ≤ μ.maximalRearrangement f t + μ.maximalRearrangement g t`. -/
theorem maximalRearrangement_add_le (_hf : AEMeasurable f μ) (_hg : AEMeasurable g μ) (t : ℝ) :
    μ.maximalRearrangement (f + g) t ≤
      μ.maximalRearrangement f t + μ.maximalRearrangement g t := by
  rcases le_or_gt t 0 with ht | ht
  · rw [μ.maximalRearrangement_of_nonpos _ ht, μ.maximalRearrangement_of_nonpos _ ht,
      μ.maximalRearrangement_of_nonpos _ ht]
    exact ENNReal.essSup_add_le f g
  · rw [μ.maximalRearrangement_of_pos _ ht, μ.maximalRearrangement_of_pos _ ht,
      μ.maximalRearrangement_of_pos _ ht, ← mul_add]
    exact mul_le_mul_right
      (by simpa only [integratedDecreasingRearrangement_apply] using
        μ.integratedDecreasingRearrangement_add_le f g t) _

end Subadditivity

section Seminormed

variable {α E : Type*} [MeasurableSpace α] [SeminormedAddCommGroup E] (μ : Measure α)

/-- **Subadditivity of the maximal rearrangement for vector-valued mappings.** For `μ`-almost
everywhere strongly measurable mappings `F, G : α → E` into a seminormed additive commutative group
and every `t : ℝ`, the maximal rearrangement of `‖(F + G) ·‖ₑ` at `t` is bounded by the sum of the
maximal rearrangements of `‖F ·‖ₑ` and `‖G ·‖ₑ` at `t`. -/
theorem maximalRearrangement_enorm_add_le {F G : α → E} (hF : AEStronglyMeasurable F μ)
    (hG : AEStronglyMeasurable G μ) (t : ℝ) :
    μ.maximalRearrangement (‖(F + G) ·‖ₑ) t ≤
      μ.maximalRearrangement (‖F ·‖ₑ) t + μ.maximalRearrangement (‖G ·‖ₑ) t :=
  (μ.maximalRearrangement_mono (fun x ↦ eNorm_add_le (F x) (G x)) t).trans
    (μ.maximalRearrangement_add_le hF.eNorm hG.eNorm t)

end Seminormed

section HardyInequality

variable {α : Type*} [MeasurableSpace α] (μ : Measure α)

/-- **Rescaled `(0, 1)` integral representation of the maximal rearrangement.** For every `0 < t`,
`μ.maximalRearrangement f t = ∫⁻ u in Set.Ioo 0 1, μ.decreasingRearrangement f (u * t)`. -/
theorem maximalRearrangement_eq_lintegral_Ioo_zero_one (f : α → ℝ≥0∞) {t : ℝ} (ht : 0 < t) :
    μ.maximalRearrangement f t = ∫⁻ u in Ioo (0 : ℝ) 1, μ.decreasingRearrangement f (u * t) := by
  rw [μ.maximalRearrangement_of_pos f ht, Measure.restrict_congr_set Ioo_ae_eq_Ioc.symm]
  set e := (Homeomorph.mulRight₀ t ht.ne').toMeasurableEquiv
  have he : volume.map e = ENNReal.ofReal |t⁻¹| • volume := Real.map_volume_mul_right ht.ne'
  have hmap := TauCeti.setLIntegral_comp_preimage_of_map_eq_smul he
    (μ.decreasingRearrangement f) (Ioo 0 t)
  have hpre : e ⁻¹' Ioo 0 t = Ioo (0 : ℝ) 1 := by
    ext u
    simp only [e, mem_preimage, Homeomorph.toMeasurableEquiv_coe, Homeomorph.coe_mulRight₀, mem_Ioo]
    exact ⟨fun ⟨h0, h1⟩ ↦ ⟨pos_of_mul_pos_left h0 ht.le, (mul_lt_iff_lt_one_left ht).1 h1⟩,
      fun ⟨h0, h1⟩ ↦ ⟨mul_pos h0 ht, (mul_lt_iff_lt_one_left ht).2 h1⟩⟩
  rw [hpre] at hmap
  simp only [e, Homeomorph.toMeasurableEquiv_coe, Homeomorph.coe_mulRight₀, abs_inv,
    abs_of_pos ht, ENNReal.ofReal_inv_of_pos ht] at hmap
  exact hmap.symm

/-- **Hardy's averaging inequality for the maximal rearrangement.** For any measure `μ`, any
function `f : α → ℝ≥0∞` (without measurability or `σ`-finiteness assumptions), and any `1 < p`,
the `Lᵖ(0, ∞)` seminorm of `μ.maximalRearrangement f` is bounded by `ENNReal.ofReal (p / (p - 1))`
times the `Lᵖ(0, ∞)` seminorm of `μ.decreasingRearrangement f`. -/
theorem lintegral_rpow_maximalRearrangement_le (f : α → ℝ≥0∞) {p : ℝ} (hp : 1 < p) :
    (∫⁻ t in Ioi (0 : ℝ), μ.maximalRearrangement f t ^ p) ^ (1 / p) ≤
      ENNReal.ofReal (p / (p - 1)) *
        (∫⁻ t in Ioi (0 : ℝ), μ.decreasingRearrangement f t ^ p) ^ (1 / p) := by
  have hp0 : 0 < p := zero_lt_one.trans hp
  have hrewrite : ∫⁻ t in Ioi (0 : ℝ), μ.maximalRearrangement f t ^ p =
      ∫⁻ t in Ioi (0 : ℝ),
        (∫⁻ u in Ioo (0 : ℝ) 1, μ.decreasingRearrangement f (u * t)) ^ p :=
    setLIntegral_congr_fun measurableSet_Ioi fun t (ht : 0 < t) ↦ by
      rw [μ.maximalRearrangement_eq_lintegral_Ioo_zero_one f ht]
  rw [hrewrite]
  set F : ℝ → ℝ → ℝ≥0∞ := fun t u ↦ μ.decreasingRearrangement f (u * t)
  have hF : Measurable (Function.uncurry F) :=
    (μ.measurable_decreasingRearrangement f).comp (measurable_snd.mul measurable_fst)
  calc (∫⁻ t in Ioi (0 : ℝ), (∫⁻ u in Ioo (0 : ℝ) 1, F t u) ^ p) ^ (1 / p)
      ≤ ∫⁻ u in Ioo (0 : ℝ) 1, (∫⁻ t in Ioi (0 : ℝ), F t u ^ p) ^ (1 / p) :=
        TauCeti.lintegral_Lp_lintegral_le hF.aemeasurable hp.le
    _ = ∫⁻ u in Ioo (0 : ℝ) 1,
          ENNReal.ofReal (u ^ (-(1 / p))) *
            (∫⁻ s in Ioi (0 : ℝ), μ.decreasingRearrangement f s ^ p) ^ (1 / p) := by
        refine setLIntegral_congr_fun measurableSet_Ioo fun u ⟨hu0, _⟩ ↦ ?_
        have hdil := TauCeti.setLIntegral_comp_mul_left_mul_rpow
          (fun s ↦ μ.decreasingRearrangement f s ^ p) hu0 measurableSet_Ioi
          (S := Ioi (0 : ℝ)) (T := Ioi (0 : ℝ))
          (fun t ↦ ⟨fun ht ↦ mul_pos hu0 ht, fun ht ↦ pos_of_mul_pos_right ht hu0.le⟩)
          (fun t (ht : 0 < t) ↦ ht.le) 0
        simp only [Real.rpow_zero, ENNReal.ofReal_one, mul_one, zero_add] at hdil
        rw [hdil, ENNReal.mul_rpow_of_nonneg _ _ (one_div_nonneg.2 hp0.le),
          ENNReal.ofReal_rpow_of_nonneg (by positivity) (one_div_nonneg.2 hp0.le),
          ← Real.rpow_mul hu0.le, neg_one_mul]
    _ = (∫⁻ u in Ioo (0 : ℝ) 1, ENNReal.ofReal (u ^ (-(1 / p)))) *
          (∫⁻ s in Ioi (0 : ℝ), μ.decreasingRearrangement f s ^ p) ^ (1 / p) :=
        lintegral_mul_const _ (ENNReal.measurable_ofReal.comp (measurable_id.pow_const _))
    _ = ENNReal.ofReal (p / (p - 1)) *
          (∫⁻ s in Ioi (0 : ℝ), μ.decreasingRearrangement f s ^ p) ^ (1 / p) := by
        have hs : -1 < -(1 / p) := by
          have : 1 / p < 1 := (div_lt_one hp0).2 hp
          linarith
        rw [TauCeti.lintegral_ofReal_rpow_Ioo hs zero_le_one, Real.one_rpow]
        congr 2
        have hdenom : -(1 / p) + 1 = (p - 1) / p := by
          rw [eq_div_iff hp0.ne', add_mul, one_mul, neg_mul, one_div_mul_cancel hp0.ne']
          ring
        rw [hdenom, one_div_div]

/-- **Hardy's `Lᵖ` inequality for `μ`-almost everywhere measurable functions.** When `f : α → ℝ≥0∞`
is `μ`-almost everywhere measurable and `1 < p`, equimeasurability identifies the right-hand `Lᵖ`
integral of `f*` with `∫⁻ x, f x ^ p ∂μ`. -/
theorem lintegral_rpow_maximalRearrangement_le_of_aemeasurable {f : α → ℝ≥0∞}
    (hf : AEMeasurable f μ) {p : ℝ} (hp : 1 < p) :
    (∫⁻ t in Ioi (0 : ℝ), μ.maximalRearrangement f t ^ p) ^ (1 / p) ≤
      ENNReal.ofReal (p / (p - 1)) * (∫⁻ x, f x ^ p ∂μ) ^ (1 / p) := by
  rw [← μ.lintegral_rpow_decreasingRearrangement hf (zero_lt_one.trans hp)]
  exact μ.lintegral_rpow_maximalRearrangement_le f hp

end HardyInequality

end MeasureTheory.Measure

namespace MeasureTheory

section Submajorization

variable {α β γ : Type*} [MeasurableSpace α] [MeasurableSpace β] [MeasurableSpace γ]

/-- **Hardy–Littlewood–Pólya submajorization (`f ≺_w g`).** A function `f : α → ℝ≥0∞` on `(α, μ)`
is submajorized by `g : β → ℝ≥0∞` on `(β, ν)` if for every `t > 0`, the cumulative integral of
`μ.decreasingRearrangement f` on `(0, t]` is at most that of `ν.decreasingRearrangement g`. -/
def Submajorizes (f : α → ℝ≥0∞) (μ : Measure α) (g : β → ℝ≥0∞) (ν : Measure β) : Prop :=
  ∀ t : ℝ, 0 < t →
    ∫⁻ s in Ioc 0 t, μ.decreasingRearrangement f s ≤
      ∫⁻ s in Ioc 0 t, ν.decreasingRearrangement g s

/-- Equivalence characterization of `MeasureTheory.Submajorizes`. -/
@[simp, grind =]
theorem submajorizes_iff {f : α → ℝ≥0∞} {μ : Measure α} {g : β → ℝ≥0∞} {ν : Measure β} :
    Submajorizes f μ g ν ↔
      ∀ t : ℝ, 0 < t →
        ∫⁻ s in Ioc 0 t, μ.decreasingRearrangement f s ≤
          ∫⁻ s in Ioc 0 t, ν.decreasingRearrangement g s :=
  (Iff.rfl)

/-- Submajorization `Submajorizes f μ g ν` is equivalent to pointwise dominance
`μ.maximalRearrangement f t ≤ ν.maximalRearrangement g t` for all `0 < t`. -/
theorem submajorizes_iff_maximalRearrangement_le {f : α → ℝ≥0∞} {μ : Measure α}
    {g : β → ℝ≥0∞} {ν : Measure β} :
    Submajorizes f μ g ν ↔
      ∀ t : ℝ, 0 < t → μ.maximalRearrangement f t ≤ ν.maximalRearrangement g t := by
  refine forall₂_congr fun t ht ↦ ?_
  rw [μ.maximalRearrangement_of_pos f ht, ν.maximalRearrangement_of_pos g ht,
    ENNReal.mul_le_mul_iff_right (ENNReal.inv_ne_zero.2 ENNReal.ofReal_ne_top)
      (ENNReal.inv_ne_top.2 (ENNReal.ofReal_pos.2 ht).ne')]

/-- Submajorization is reflexive. -/
theorem Submajorizes.refl (f : α → ℝ≥0∞) (μ : Measure α) : Submajorizes f μ f μ :=
  fun _ _ ↦ le_rfl

/-- Submajorization is transitive across arbitrary measure spaces. -/
theorem Submajorizes.trans {f : α → ℝ≥0∞} {μ : Measure α} {g : β → ℝ≥0∞} {ν : Measure β}
    {h : γ → ℝ≥0∞} {κ : Measure γ} (hfg : Submajorizes f μ g ν) (hgh : Submajorizes g ν h κ) :
    Submajorizes f μ h κ :=
  fun t ht ↦ (hfg t ht).trans (hgh t ht)

/-- Almost-everywhere pointwise dominance on a common measure space implies submajorization. -/
theorem Submajorizes.of_le_ae {f₁ f₂ : α → ℝ≥0∞} {μ : Measure α} (h : f₁ ≤ᵐ[μ] f₂) :
    Submajorizes f₁ μ f₂ μ :=
  fun _ _ ↦ lintegral_mono fun s ↦ μ.decreasingRearrangement_mono_ae h s

/-- **Hardy–Littlewood–Pólya and Chong–Rice level-truncation duality.** For a `μ`-almost everywhere
measurable function `f : α → ℝ≥0∞` and a `ν`-almost everywhere measurable function `g : β → ℝ≥0∞`
on arbitrary measure spaces, `f` is submajorized by `g` if and only if for every threshold
`c : ℝ≥0∞`, `∫⁻ x, (f x - c) ∂μ ≤ ∫⁻ y, (g y - c) ∂ν`. -/
theorem submajorizes_iff_forall_lintegral_sub_le {f : α → ℝ≥0∞} {μ : Measure α}
    {g : β → ℝ≥0∞} {ν : Measure β} (hf : AEMeasurable f μ) (hg : AEMeasurable g ν) :
    Submajorizes f μ g ν ↔ ∀ c : ℝ≥0∞, ∫⁻ x, (f x - c) ∂μ ≤ ∫⁻ y, (g y - c) ∂ν := by
  constructor
  · intro hsub c
    rcases eq_or_ne c ∞ with rfl | hc
    · simp
    rcases eq_or_ne (μ {x | c < f x}) ∞ with hm | hm
    · have hle_n : ∀ n : ℕ,
          ∫⁻ s in Ioc 0 ((n : ℝ) + 1), (μ.decreasingRearrangement f s - c) ≤
            ∫⁻ y, (g y - c) ∂ν := fun n ↦ by
        set t : ℝ := (n : ℝ) + 1
        have ht : 0 < t := by positivity
        have hgt : ∀ s ∈ Ioc 0 t, c ≤ μ.decreasingRearrangement f s := fun s _ ↦ by
          refine le_of_lt (μ.lt_decreasingRearrangement_iff.2 ?_)
          rw [hm]
          exact ENNReal.ofReal_lt_top
        have hsplit : ∫⁻ s in Ioc 0 t, μ.decreasingRearrangement f s =
            (∫⁻ s in Ioc 0 t, (μ.decreasingRearrangement f s - c)) + ENNReal.ofReal t * c := by
          rw [← setLIntegral_congr_fun measurableSet_Ioc fun s hs ↦
              tsub_add_cancel_of_le (hgt s hs),
            lintegral_add_right _ measurable_const, setLIntegral_const, Real.volume_Ioc,
            sub_zero, mul_comm]
        have hbound : (∫⁻ s in Ioc 0 t, (μ.decreasingRearrangement f s - c)) +
            ENNReal.ofReal t * c ≤ ∫⁻ y, (g y - c) ∂ν + ENNReal.ofReal t * c :=
          hsplit ▸ (hsub t ht).trans
            (by simpa only [Measure.integratedDecreasingRearrangement_apply] using
              ν.integratedDecreasingRearrangement_le_lintegral_sub hg t c)
        exact ENNReal.le_of_add_le_add_right (ENNReal.mul_ne_top ENNReal.ofReal_ne_top hc) hbound
      have hiUnion : (⋃ n : ℕ, Ioc (0 : ℝ) ((n : ℝ) + 1)) = Ioi 0 := by
        ext s
        simp only [mem_iUnion, mem_Ioc, mem_Ioi]
        refine ⟨fun ⟨_, hs, _⟩ ↦ hs, fun hs ↦ ?_⟩
        obtain ⟨n, hn⟩ := exists_nat_ge s
        exact ⟨n, hs, hn.trans (by linarith)⟩
      have hdir : Directed (· ⊆ ·) (fun n : ℕ ↦ Ioc (0 : ℝ) ((n : ℝ) + 1)) :=
        Monotone.directed_le fun i j hij ↦
          Ioc_subset_Ioc_right (by exact_mod_cast Nat.add_le_add_right hij 1)
      calc ∫⁻ x, (f x - c) ∂μ
          = ∫⁻ s in Ioi 0, μ.decreasingRearrangement (fun x ↦ f x - c) s :=
            (μ.lintegral_decreasingRearrangement (hf.sub_const c)).symm
        _ = ∫⁻ s in ⋃ n : ℕ, Ioc (0 : ℝ) ((n : ℝ) + 1), (μ.decreasingRearrangement f s - c) := by
            simp_rw [μ.decreasingRearrangement_sub_const, hiUnion]
        _ = ⨆ n : ℕ, ∫⁻ s in Ioc 0 ((n : ℝ) + 1), (μ.decreasingRearrangement f s - c) :=
            setLIntegral_iUnion_of_directed _ hdir
        _ ≤ ∫⁻ y, (g y - c) ∂ν := iSup_le hle_n
    · rcases eq_or_ne (μ {x | c < f x}) 0 with hm0 | hm0
      · have hae : ∀ᵐ x ∂μ, f x - c = 0 := by
          filter_upwards [measure_eq_zero_iff_ae_notMem.1 hm0] with x hx
          exact tsub_eq_zero_of_le (not_lt.1 hx)
        simp [lintegral_congr_ae hae]
      · set t := (μ {x | c < f x}).toReal
        have ht : 0 < t := ENNReal.toReal_pos hm0 hm
        have hmt : ENNReal.ofReal t = μ {x | c < f x} := ENNReal.ofReal_toReal hm
        have htail : ∫⁻ s in Ioi t, (μ.decreasingRearrangement f s - c) = 0 := by
          refine (setLIntegral_congr_fun measurableSet_Ioi (g := fun _ ↦ 0)
            fun s (hs : t < s) ↦ ?_).trans lintegral_zero
          refine tsub_eq_zero_of_le (μ.decreasingRearrangement_le_iff.2 ?_)
          rw [← hmt]
          exact ENNReal.ofReal_le_ofReal hs.le
        have hgt : ∀ s ∈ Ioo 0 t, c ≤ μ.decreasingRearrangement f s := fun s hs ↦ by
          refine le_of_lt (μ.lt_decreasingRearrangement_iff.2 ?_)
          rw [← hmt]
          exact (ENNReal.ofReal_lt_ofReal_iff ht).2 hs.2
        have hhead : ∫⁻ s in Ioc 0 t, μ.decreasingRearrangement f s =
            (∫⁻ s in Ioc 0 t, (μ.decreasingRearrangement f s - c)) +
              μ {x | c < f x} * c := by
          rw [Measure.restrict_congr_set Ioo_ae_eq_Ioc.symm,
            ← setLIntegral_congr_fun measurableSet_Ioo fun s hs ↦
              tsub_add_cancel_of_le (hgt s hs),
            lintegral_add_right _ measurable_const, setLIntegral_const, Real.volume_Ioo,
            sub_zero, hmt, mul_comm, Measure.restrict_congr_set Ioo_ae_eq_Ioc]
        have htot : ∫⁻ x, (f x - c) ∂μ =
            ∫⁻ s in Ioc 0 t, (μ.decreasingRearrangement f s - c) := by
          rw [← μ.lintegral_decreasingRearrangement (hf.sub_const c),
            ← Ioc_union_Ioi_eq_Ioi ht.le,
            lintegral_union measurableSet_Ioi (Ioc_disjoint_Ioi le_rfl)]
          simp_rw [μ.decreasingRearrangement_sub_const, htail, add_zero]
        have hbound : (∫⁻ x, (f x - c) ∂μ) + μ {x | c < f x} * c ≤
            (∫⁻ y, (g y - c) ∂ν) + μ {x | c < f x} * c := by
          calc (∫⁻ x, (f x - c) ∂μ) + μ {x | c < f x} * c
              = ∫⁻ s in Ioc 0 t, μ.decreasingRearrangement f s := by rw [htot, hhead]
            _ ≤ ∫⁻ s in Ioc 0 t, ν.decreasingRearrangement g s := hsub t ht
            _ ≤ (∫⁻ y, (g y - c) ∂ν) + ENNReal.ofReal t * c := by
                simpa only [Measure.integratedDecreasingRearrangement_apply] using
                  ν.integratedDecreasingRearrangement_le_lintegral_sub hg t c
            _ = (∫⁻ y, (g y - c) ∂ν) + μ {x | c < f x} * c := by rw [hmt]
        exact ENNReal.le_of_add_le_add_right (ENNReal.mul_ne_top hm hc) hbound
  · intro hle t ht
    rw [← μ.integratedDecreasingRearrangement_apply f t,
      ← ν.integratedDecreasingRearrangement_apply g t,
      μ.integratedDecreasingRearrangement_eq_iInf_lintegral_sub hf t,
      ν.integratedDecreasingRearrangement_eq_iInf_lintegral_sub hg t]
    exact iInf_mono fun c ↦ add_le_add (hle c) le_rfl

/-- **Non-vacuity witness for `Submajorizes` on `Fin 2`.** Under counting measure on `Fin 2`, the
constant profile `fun _ ↦ 1` is submajorized by the concentrated profile
`({0} : Set (Fin 2)).indicator (fun _ ↦ 2)`. -/
theorem submajorizes_const_one_indicator_two_count :
    Submajorizes (fun _ : Fin 2 ↦ (1 : ℝ≥0∞)) Measure.count
      (({0} : Set (Fin 2)).indicator (fun _ ↦ (2 : ℝ≥0∞))) Measure.count := by
  rw [submajorizes_iff_forall_lintegral_sub_le aemeasurable_const
    (aemeasurable_const.indicator (MeasurableSet.singleton 0))]
  intro c
  rw [lintegral_fintype, lintegral_fintype]
  simp only [Fin.sum_univ_two, Fin.isValue, Measure.count_singleton, mul_one, mem_singleton_iff,
    indicator_of_mem, one_ne_zero, not_false_eq_true, indicator_of_notMem, zero_tsub, add_zero]
  rcases le_or_gt 1 c with hc | hc
  · simp [tsub_eq_zero_of_le hc]
  · refine ENNReal.le_sub_of_add_le_right (ne_top_of_lt hc) ?_
    calc (1 - c) + (1 - c) + c
        = (1 - c) + (1 - c + c) := add_assoc _ _ _
      _ = (1 - c) + 1 := by rw [tsub_add_cancel_of_le hc.le]
      _ ≤ 1 + 1 := add_le_add_left tsub_le_self 1
      _ = 2 := one_add_one_eq_two

/-- **Negative (asymmetry) witness for `Submajorizes` on `Fin 2`.** Under counting measure on
`Fin 2`, the concentrated profile `({0} : Set (Fin 2)).indicator (fun _ ↦ 2)` is *not*
submajorized by the constant profile `fun _ ↦ 1`. -/
theorem not_submajorizes_indicator_two_const_one_count :
    ¬ Submajorizes (({0} : Set (Fin 2)).indicator (fun _ : Fin 2 ↦ (2 : ℝ≥0∞))) Measure.count
        (fun _ : Fin 2 ↦ (1 : ℝ≥0∞)) Measure.count := by
  rw [submajorizes_iff_forall_lintegral_sub_le
    (aemeasurable_const.indicator (MeasurableSet.singleton 0)) aemeasurable_const]
  intro h
  have h1 := h 1
  rw [lintegral_fintype, lintegral_fintype] at h1
  simp only [Fin.sum_univ_two, Fin.isValue, mem_singleton_iff, indicator_of_mem,
    Measure.count_singleton, mul_one, one_ne_zero, not_false_eq_true, indicator_of_notMem,
    zero_tsub, add_zero, tsub_self] at h1
  have htwo : (2 : ℝ≥0∞) - 1 = 1 := by
    rw [(one_add_one_eq_two : (1 : ℝ≥0∞) + 1 = 2).symm,
      ENNReal.add_sub_cancel_right ENNReal.one_ne_top]
  rw [htwo] at h1
  exact one_ne_zero (nonpos_iff_eq_zero.1 h1)

/-- Strict submajorization witness on a `[Nontrivial]` carrier (`Fin 2` with counting measure):
there exist functions `f, g : Fin 2 → ℝ≥0∞` such that `Submajorizes f Measure.count g Measure.count`
holds while `Submajorizes g Measure.count f Measure.count` fails. -/
theorem exists_submajorizes_and_not_symm :
    ∃ f g : Fin 2 → ℝ≥0∞,
      Submajorizes f Measure.count g Measure.count ∧
        ¬ Submajorizes g Measure.count f Measure.count :=
  ⟨fun _ ↦ 1, ({0} : Set (Fin 2)).indicator (fun _ ↦ 2),
    submajorizes_const_one_indicator_two_count,
    not_submajorizes_indicator_two_const_one_count⟩

end Submajorization

end MeasureTheory
