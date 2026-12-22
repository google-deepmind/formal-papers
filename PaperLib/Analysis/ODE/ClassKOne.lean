module

public import PaperLib.Analysis.ODE.ControlBarrier
public import PaperLib.Analysis.ODE.FilippovSignum
public import TauCeti.Analysis.SpecialFunctions.IncompleteBeta.Basic
public import TauCeti.Analysis.SpecialFunctions.IncompleteGamma.Basic

/-!
# Unit-Normalized Comparison Functions and Dead-Zone Signum Resolvents

Unit-normalized comparison functions of class $\mathcal{K}^1$, order-topological inversion,
integral probability-density representations, canonical special-function families, and
maximal-monotone Filippov signum resolvents on $\mathbb{R}$.

## Main declarations

- `ODE.IsClassK.apply_pos_iff`, `ODE.IsClassKOne`, `ODE.classKOneInv`, `ODE.IsClassKOne.orderIso`,
  `ODE.IsClassKOne.homeomorph`, `ODE.IsClassKOne.rpow`, `ODE.IsClassKOne.comp_isClassKInf`,
  `ODE.IsClassKInf.div_add_one`, `ODE.IsClassKOne.div_one_sub`.
- `ODE.IsClassKOne.deriv_nonneg_of_hasDerivWithinAt`,
  `ODE.IsClassKOne.eq_intervalIntegral_of_hasDerivWithinAt`,
  `ODE.IsClassKOne.integrableOn_Ioi_and_integral_eq_one_of_hasDerivWithinAt`,
  `ODE.IsClassKOne.exists_pos_density_iff`, `ODE.isClassKOne_intervalIntegral_of_pos_on_Ioi`,
  `ODE.classKOneSq`, `ODE.not_exists_pos_density_classKOneSq`,
  `ODE.IsClassKOne.pos_at_zero_of_hasDerivWithinAt_le_zero`, `ODE.classKOneDeg`.
- `ODE.arctanClassKOne`, `ODE.ratClassKOne`, `ODE.expClassKOne`, `ODE.gammaClassKOne`,
  `ODE.betaClassKOne`.
- `ODE.signedClassKOnePow`, `ODE.signedClassKOnePowInv`, `ODE.IsClassKOne.signedPowHomeomorph`,
  `ODE.shiftedSignumSet`, `ODE.shiftedSignum`, `ODE.signumResolvent`,
  `ODE.mem_shiftedSignumSet_iff_eq_signumResolvent`.

## References

* Esteban Jiménez-Rodríguez, Rodrigo Aldana-López, Juan D. Sánchez-Torres, David
  Gómez-Gutiérrez, Alexander G. Loukianov, *Consistent Discretization of a Class of
  Predefined-Time Stable Systems*, arXiv:2001.08318 (2020) (source licensed under CC BY 4.0).
-/

@[expose] public section

open Filter intervalIntegral MeasureTheory Metric Set
open scoped Interval Topology

namespace ODE

/-! ## 1. Class $\mathcal{K}^1$ Comparison Functions, Inversion, and Closure -/

section ClassKOneBasic
/-- For a class-$\mathcal{K}$ function `κ` and `0 ≤ r`, `0 < κ r` holds iff `0 < r`. -/
theorem IsClassK.apply_pos_iff {κ : ℝ → ℝ} (hκ : IsClassK κ) {r : ℝ} (hr : 0 ≤ r) :
    0 < κ r ↔ 0 < r :=
  ⟨fun h ↦ hr.eq_or_lt.resolve_left fun h0 ↦ by simp [← h0, hκ.map_zero] at h, hκ.pos⟩

/-- Class-$\mathcal{K}^1$ comparison function: class $\mathcal{K}$ on `[0, ∞)` tending to `1`. -/
def IsClassKOne (κ : ℝ → ℝ) : Prop := IsClassK κ ∧ Tendsto κ atTop (𝓝 1)

theorem isClassKOne_def (κ : ℝ → ℝ) : IsClassKOne κ = (IsClassK κ ∧ Tendsto κ atTop (𝓝 1)) := rfl

@[simp, grind =] theorem isClassKOne_iff {κ : ℝ → ℝ} :
    IsClassKOne κ ↔ IsClassK κ ∧ Tendsto κ atTop (𝓝 1) := Iff.rfl

namespace IsClassKOne
variable {κ : ℝ → ℝ} {r : ℝ}
theorem isClassK (hκ : IsClassKOne κ) : IsClassK κ := (isClassKOne_iff.mp hκ).1

theorem continuousOn (hκ : IsClassKOne κ) : ContinuousOn κ (Ici 0) := hκ.isClassK.continuousOn

theorem strictMonoOn (hκ : IsClassKOne κ) : StrictMonoOn κ (Ici 0) := hκ.isClassK.strictMonoOn

theorem monotoneOn (hκ : IsClassKOne κ) : MonotoneOn κ (Ici 0) := hκ.isClassK.monotoneOn

theorem map_zero (hκ : IsClassKOne κ) : κ 0 = 0 := hκ.isClassK.map_zero

theorem tendsto_atTop (hκ : IsClassKOne κ) : Tendsto κ atTop (𝓝 1) := (isClassKOne_iff.mp hκ).2

/-- Nonnegativity of a class-$\mathcal{K}^1$ function on `[0, ∞)`. -/
theorem apply_nonneg (hκ : IsClassKOne κ) (hr : 0 ≤ r) : 0 ≤ κ r := hκ.isClassK.nonneg hr

/-- Every class-$\mathcal{K}^1$ function stays strictly below `1` on `[0, ∞)`. -/
theorem apply_lt_one (hκ : IsClassKOne κ) (hr : 0 ≤ r) : κ r < 1 := by
  refine lt_of_lt_of_le (hκ.strictMonoOn hr (by linarith : 0 ≤ r + 1) (lt_add_one r))
    (ge_of_tendsto hκ.tendsto_atTop ?_)
  filter_upwards [eventually_ge_atTop (r + 1)] with s hs
  exact hκ.monotoneOn (by linarith : 0 ≤ r + 1) (by linarith : 0 ≤ s) hs

/-- Every class-$\mathcal{K}^1$ function maps nonnegative arguments into `[0, 1)`. -/
theorem apply_mem_Ico (hκ : IsClassKOne κ) (hr : 0 ≤ r) : κ r ∈ Ico 0 1 :=
  ⟨hκ.apply_nonneg hr, hκ.apply_lt_one hr⟩

/-- `MapsTo` formulation of the `[0, 1)`-range bound for class $\mathcal{K}^1$. -/
theorem mapsTo_Ico (hκ : IsClassKOne κ) : MapsTo κ (Ici 0) (Ico 0 1) := fun _ ↦ hκ.apply_mem_Ico

/-- For `0 ≤ r`, `0 < κ r` holds if and only if `0 < r`. -/
theorem apply_pos_iff (hκ : IsClassKOne κ) (hr : 0 ≤ r) : 0 < κ r ↔ 0 < r :=
  hκ.isClassK.apply_pos_iff hr

/-- Evaluating a class-$\mathcal{K}^1$ function at `|x|` yields a point in `[0, 1)`. -/
theorem apply_abs_mem_Ico (hκ : IsClassKOne κ) (x : ℝ) : κ |x| ∈ Ico 0 1 :=
  hκ.apply_mem_Ico (abs_nonneg x)

/-- Injectivity of a class-$\mathcal{K}^1$ function on `[0, ∞)`. -/
theorem injOn (hκ : IsClassKOne κ) : InjOn κ (Ici 0) := hκ.strictMonoOn.injOn

/-- Surjectivity of a class-$\mathcal{K}^1$ function from `[0, ∞)` onto `[0, 1)`. -/
theorem surjOn (hκ : IsClassKOne κ) : SurjOn κ (Ici 0) (Ico 0 1) := by
  intro y hy
  obtain ⟨R, hRy, hR0⟩ :=
    ((hκ.tendsto_atTop.eventually (Ioi_mem_nhds hy.2)).and (eventually_ge_atTop (0 : ℝ))).exists
  obtain ⟨x, hx, hκx⟩ := intermediate_value_Icc hR0 (hκ.continuousOn.mono Icc_subset_Ici_self)
    ⟨by simpa [hκ.map_zero] using hy.1, hRy.le⟩
  exact ⟨x, hx.1, hκx⟩

/-- Bijectivity of a class-$\mathcal{K}^1$ function between `[0, ∞)` and `[0, 1)`. -/
theorem bijOn (hκ : IsClassKOne κ) : BijOn κ (Ici 0) (Ico 0 1) :=
  ⟨hκ.mapsTo_Ico, hκ.injOn, hκ.surjOn⟩
end IsClassKOne

/-- Extended inverse `κ⁻¹` of a class-$\mathcal{K}^1$ function, clamped to `0` off `[0, 1)`. -/
noncomputable def classKOneInv (κ : ℝ → ℝ) (y : ℝ) : ℝ :=
  if y ∈ Set.Ioo (0 : ℝ) 1 then
    @dite ℝ (∃ r : ℝ, 0 ≤ r ∧ κ r = y) (Classical.propDecidable _) (Classical.choose ·) fun _ ↦ 0
  else 0

theorem classKOneInv_def (κ : ℝ → ℝ) (y : ℝ) :
    classKOneInv κ y = if y ∈ Set.Ioo (0 : ℝ) 1 then
      @dite ℝ (∃ r : ℝ, 0 ≤ r ∧ κ r = y) (Classical.propDecidable _) (Classical.choose ·) fun _ ↦ 0
    else 0 := rfl

/-- `ODE.classKOneInv` is everywhere nonnegative on `ℝ`. -/
theorem classKOneInv_nonneg (κ : ℝ → ℝ) (y : ℝ) : 0 ≤ classKOneInv κ y := by
  rw [classKOneInv_def]; split_ifs with _ h
  · exact (Classical.choose_spec h).1
  · exact le_rfl
  · exact le_rfl

/-- Outside `[0, 1)`, `ODE.classKOneInv` vanishes by clamping. -/
theorem classKOneInv_of_not_mem_Ico (κ : ℝ → ℝ) {y : ℝ} (hy : y ∉ Set.Ico (0 : ℝ) 1) :
    classKOneInv κ y = 0 := ite_eq_right fun hy' ↦ hy ⟨hy'.1.le, hy'.2⟩

/-- For `y ≤ 0`, `classKOneInv κ y = 0`. -/
theorem classKOneInv_of_nonpos (κ : ℝ → ℝ) {y : ℝ} (hy : y ≤ 0) : classKOneInv κ y = 0 :=
  ite_eq_right fun hy' ↦ not_lt_of_ge hy hy'.1

@[simp, grind =] theorem classKOneInv_zero (κ : ℝ → ℝ) : classKOneInv κ 0 = 0 :=
  classKOneInv_of_nonpos κ le_rfl

/-- Right-inverse identity `κ (classKOneInv κ y) = y` for `y ∈ [0, 1)`. -/
theorem IsClassKOne.apply_classKOneInv {κ : ℝ → ℝ} (hκ : IsClassKOne κ) {y : ℝ}
    (hy0 : 0 ≤ y) (hy1 : y < 1) : κ (classKOneInv κ y) = y := by
  rcases hy0.eq_or_lt with rfl | hy0'
  · simp [hκ.map_zero]
  · have hex : ∃ r : ℝ, 0 ≤ r ∧ κ r = y := hκ.surjOn ⟨hy0'.le, hy1⟩
    rw [classKOneInv_def, ite_eq_left ⟨hy0', hy1⟩, dite_eq_left hex]
    exact (Classical.choose_spec hex).2

/-- Left-inverse identity `classKOneInv κ (κ r) = r` for `0 ≤ r`. -/
theorem IsClassKOne.classKOneInv_apply {κ : ℝ → ℝ} (hκ : IsClassKOne κ) {r : ℝ} (hr : 0 ≤ r) :
    classKOneInv κ (κ r) = r :=
  hκ.injOn (classKOneInv_nonneg κ (κ r)) hr
    (hκ.apply_classKOneInv (hκ.apply_nonneg hr) (hκ.apply_lt_one hr))

private lemma classKOneInv_eq_of_apply {κ : ℝ → ℝ} (hκ : IsClassKOne κ) {r y : ℝ} (hr : 0 ≤ r)
    (h : κ r = y) : classKOneInv κ y = r := h ▸ hκ.classKOneInv_apply hr

namespace IsClassKOne
variable {κ : ℝ → ℝ}
/-- On `[0, 1)`, `classKOneInv κ y = 0` holds if and only if `y = 0`. -/
theorem classKOneInv_eq_zero_iff (hκ : IsClassKOne κ) {y : ℝ} (hy0 : 0 ≤ y) (hy1 : y < 1) :
    classKOneInv κ y = 0 ↔ y = 0 :=
  ⟨fun h ↦ by rw [← hκ.apply_classKOneInv hy0 hy1, h, hκ.map_zero], fun h ↦ by simp [h]⟩

/-- On `[0, 1)`, `0 < classKOneInv κ y` holds if and only if `0 < y`. -/
theorem classKOneInv_pos_iff (hκ : IsClassKOne κ) {y : ℝ} (hy0 : 0 ≤ y) (hy1 : y < 1) :
    0 < classKOneInv κ y ↔ 0 < y := by
  have hz := hκ.classKOneInv_eq_zero_iff hy0 hy1
  exact ⟨fun h ↦ hy0.lt_of_ne fun h0 ↦ h.ne' (hz.mpr h0.symm),
    fun h ↦ (classKOneInv_nonneg κ y).lt_of_ne fun h0 ↦ h.ne' (hz.mp h0.symm)⟩

/-- Strict monotonicity of `classKOneInv κ` on `[0, 1)`. -/
theorem strictMonoOn_classKOneInv (hκ : IsClassKOne κ) :
    StrictMonoOn (classKOneInv κ) (Ico 0 1) := by
  intro y₁ hy₁ y₂ hy₂ hlt
  rw [← hκ.apply_classKOneInv hy₁.1 hy₁.2, ← hκ.apply_classKOneInv hy₂.1 hy₂.2] at hlt
  exact hκ.isClassK.lt_of_apply_lt (classKOneInv_nonneg κ y₁) (classKOneInv_nonneg κ y₂) hlt

/-- Monotonicity of `classKOneInv κ` across `(-∞, 1)`. -/
theorem monotoneOn_classKOneInv_Iio (hκ : IsClassKOne κ) :
    MonotoneOn (classKOneInv κ) (Iio 1) := fun y₁ hy₁ y₂ hy₂ hle ↦
  (le_or_gt y₁ 0).elim (fun hy₁0 ↦ (classKOneInv_of_nonpos κ hy₁0).symm ▸ classKOneInv_nonneg κ y₂)
    fun hy₁0 ↦ hκ.strictMonoOn_classKOneInv.monotoneOn ⟨hy₁0.le, hy₁⟩ ⟨hy₁0.le.trans hle, hy₂⟩ hle

/-- Order isomorphism `[0, ∞) ≃o [0, 1)` induced by a class-$\mathcal{K}^1$ function. -/
noncomputable def orderIso (hκ : IsClassKOne κ) : Set.Ici (0 : ℝ) ≃o Set.Ico (0 : ℝ) 1 where
  toFun r := ⟨κ r, hκ.apply_mem_Ico r.property⟩
  invFun y := ⟨classKOneInv κ y, classKOneInv_nonneg κ y⟩
  left_inv r := Subtype.ext (hκ.classKOneInv_apply r.property)
  right_inv y := Subtype.ext (hκ.apply_classKOneInv y.property.1 y.property.2)
  map_rel_iff' {a b} := hκ.strictMonoOn.le_iff_le a.property b.property

@[simp] theorem orderIso_apply (hκ : IsClassKOne κ) (r : Set.Ici (0 : ℝ)) :
    (hκ.orderIso r : ℝ) = κ r := rfl

@[simp] theorem orderIso_symm_apply (hκ : IsClassKOne κ) (y : Set.Ico (0 : ℝ) 1) :
    (hκ.orderIso.symm y : ℝ) = classKOneInv κ y := rfl

/-- Homeomorphism `[0, ∞) ≃ₜ [0, 1)` induced by a class-$\mathcal{K}^1$ function. -/
noncomputable def homeomorph (hκ : IsClassKOne κ) : Set.Ici (0 : ℝ) ≃ₜ Set.Ico (0 : ℝ) 1 :=
  hκ.orderIso.toHomeomorph

@[simp] theorem homeomorph_apply (hκ : IsClassKOne κ) (r : Set.Ici (0 : ℝ)) :
    (hκ.homeomorph r : ℝ) = κ r := rfl

@[simp] theorem homeomorph_symm_apply (hκ : IsClassKOne κ) (y : Set.Ico (0 : ℝ) 1) :
    (hκ.homeomorph.symm y : ℝ) = classKOneInv κ y := rfl

/-- Continuity of `classKOneInv κ` on `[0, 1)`. -/
theorem continuousOn_classKOneInv (hκ : IsClassKOne κ) :
    ContinuousOn (classKOneInv κ) (Ico 0 1) :=
  continuousOn_iff_continuous_domRestrict.mpr
    (continuous_subtypeVal.comp hκ.homeomorph.symm.continuous)

/-- Continuity of the clamped extended inverse `classKOneInv κ` on `(-∞, 1)`. -/
theorem continuousOn_classKOneInv_Iio (hκ : IsClassKOne κ) :
    ContinuousOn (classKOneInv κ) (Iio 1) := by
  intro y hy
  rcases lt_trichotomy y 0 with hy0 | rfl | hy0
  · refine ((continuousAt_const : ContinuousAt (fun _ : ℝ ↦ (0 : ℝ)) y).congr
      ?_).continuousWithinAt
    filter_upwards [Iio_mem_nhds hy0] with z hz using (classKOneInv_of_nonpos κ hz.out.le).symm
  · have h1 : ContinuousWithinAt (classKOneInv κ) (Iic 0) 0 :=
      continuousWithinAt_const.congr (fun _ hz ↦ classKOneInv_of_nonpos κ hz) (classKOneInv_zero κ)
    have hunion : Iic (0 : ℝ) ∪ Ico 0 1 = Iio 1 := by
      ext z; simp only [mem_union, mem_Iic, mem_Ico, mem_Iio]
      exact ⟨fun h ↦ h.elim (fun hz ↦ hz.trans_lt zero_lt_one) And.right,
        fun hz ↦ (le_or_gt z 0).imp id fun hz0 ↦ ⟨hz0.le, hz⟩⟩
    simpa only [hunion] using h1.union (hκ.continuousOn_classKOneInv 0 ⟨le_rfl, zero_lt_one⟩)
  · exact ((hκ.continuousOn_classKOneInv y ⟨hy0.le, hy⟩).continuousAt
      (Ico_mem_nhds hy0 hy)).continuousWithinAt

/-- Divergence `classKOneInv κ y → +∞` as `y → 1⁻`. -/
theorem tendsto_classKOneInv_nhdsLT_one (hκ : IsClassKOne κ) :
    Tendsto (classKOneInv κ) (𝓝[<] 1) atTop := by
  rw [Filter.tendsto_atTop]; intro M
  let R := max M 0
  have hR0 : 0 ≤ R := le_max_right M 0
  filter_upwards [Ioo_mem_nhdsLT (hκ.apply_lt_one hR0)] with y hy
  calc M ≤ R := le_max_left M 0
    _ = classKOneInv κ (κ R) := (hκ.classKOneInv_apply hR0).symm
    _ ≤ classKOneInv κ y := (hκ.strictMonoOn_classKOneInv ⟨hκ.apply_nonneg hR0, hκ.apply_lt_one hR0⟩
        ⟨(hκ.apply_nonneg hR0).trans hy.1.le, hy.2⟩ hy.1).le

/-- Positive real powers preserve class $\mathcal{K}^1$. -/
theorem rpow (hκ : IsClassKOne κ) {p : ℝ} (hp : 0 < p) : IsClassKOne (fun r ↦ κ r ^ p) := by
  rw [isClassKOne_iff, isClassK_iff]
  refine ⟨⟨(Real.continuous_rpow_const hp.le).comp_continuousOn hκ.continuousOn,
    by simp [hκ.map_zero, Real.zero_rpow hp.ne'],
    fun a ha b hb hab ↦ Real.rpow_lt_rpow (hκ.apply_nonneg ha) (hκ.strictMonoOn ha hb hab) hp⟩, ?_⟩
  simpa only [Function.comp_def, Real.one_rpow] using
    (Real.continuous_rpow_const hp.le).continuousAt.tendsto.comp hκ.tendsto_atTop

/-- Extended inverse of a positive power `r ↦ κ r ^ p` at any `0 ≤ y`. -/
theorem classKOneInv_rpow (hκ : IsClassKOne κ) {p : ℝ} (hp : 0 < p) {y : ℝ} (hy : 0 ≤ y) :
    classKOneInv (fun r ↦ κ r ^ p) y = classKOneInv κ (y ^ (1 / p)) := by
  have hp' : 0 < 1 / p := one_div_pos.mpr hp
  rcases lt_or_ge y 1 with hy1 | hy1
  · have hy_p : y ^ (1 / p) < 1 := by simpa using Real.rpow_lt_rpow hy hy1 hp'
    refine classKOneInv_eq_of_apply (hκ.rpow hp) (classKOneInv_nonneg κ _) ?_
    rw [hκ.apply_classKOneInv (Real.rpow_nonneg hy _) hy_p, ← Real.rpow_mul hy,
      one_div_mul_cancel hp.ne', Real.rpow_one]
  · have hy_p : 1 ≤ y ^ (1 / p) := Real.one_le_rpow hy1 hp'.le
    rw [classKOneInv_of_not_mem_Ico _ (fun h ↦ not_lt_of_ge hy1 h.2),
      classKOneInv_of_not_mem_Ico _ (fun h ↦ not_lt_of_ge hy_p h.2)]

/-- Right-composition of class $\mathcal{K}^1$ with class $\mathcal{K}_\infty$ stays in
$\mathcal{K}^1$. -/
theorem comp_isClassKInf {ψ : ℝ → ℝ} (hκ : IsClassKOne κ) (hψ : IsClassKInf ψ) :
    IsClassKOne (fun r ↦ κ (ψ r)) := ⟨hκ.isClassK.comp hψ.isClassK, hκ.tendsto_atTop.comp hψ.2⟩
end IsClassKOne

/-- Rational normalization `r ↦ ψ r / (ψ r + 1)` maps class $\mathcal{K}_\infty$ into
$\mathcal{K}^1$. -/
theorem IsClassKInf.div_add_one {ψ : ℝ → ℝ} (hψ : IsClassKInf ψ) :
    IsClassKOne (fun r ↦ ψ r / (ψ r + 1)) := by
  rw [isClassKOne_iff, isClassK_iff]
  refine ⟨⟨hψ.isClassK.continuousOn.div (hψ.isClassK.continuousOn.add continuousOn_const)
      (fun r hr ↦ by linarith [hψ.isClassK.nonneg hr]), by simp [hψ.isClassK.map_zero], ?_⟩, ?_⟩
  · intro a ha b hb hab
    rw [div_lt_div_iff₀ (by linarith [hψ.isClassK.nonneg ha])
      (by linarith [hψ.isClassK.nonneg hb])]
    nlinarith [hψ.isClassK.nonneg ha, hψ.isClassK.nonneg hb, hψ.isClassK.strictMonoOn ha hb hab]
  · have hlim : Tendsto (fun r ↦ 1 - (ψ r + 1)⁻¹) atTop (𝓝 1) := by
      simpa using tendsto_const_nhds.sub
        (tendsto_inv_atTop_zero.comp (tendsto_atTop_add_const_right _ 1 hψ.tendsto_atTop))
    refine hlim.congr' ?_
    filter_upwards [eventually_ge_atTop (0 : ℝ)] with r hr
    have hpos : ψ r + 1 ≠ 0 := by linarith [hψ.isClassK.nonneg hr]
    field_simp [hpos]; ring

/-- Odds map `r ↦ κ r / (1 - κ r)` maps class $\mathcal{K}^1$ into class $\mathcal{K}_\infty$. -/
theorem IsClassKOne.div_one_sub {κ : ℝ → ℝ} (hκ : IsClassKOne κ) :
    IsClassKInf (fun r ↦ κ r / (1 - κ r)) := by
  rw [isClassKInf_iff]
  refine ⟨⟨hκ.continuousOn.div (continuousOn_const.sub hκ.continuousOn)
      (fun r hr ↦ sub_ne_zero.mpr (hκ.apply_lt_one hr).ne'), by simp [hκ.map_zero], ?_⟩, ?_⟩
  · intro a ha b hb hab
    rw [div_lt_div_iff₀ (sub_pos.mpr (hκ.apply_lt_one ha)) (sub_pos.mpr (hκ.apply_lt_one hb))]
    nlinarith [hκ.strictMonoOn ha hb hab]
  · have hsub : Tendsto (fun r ↦ 1 - κ r) atTop (𝓝[>] 0) :=
      tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _
        (by simpa using (tendsto_const_nhds (x := (1 : ℝ))).sub hκ.tendsto_atTop)
        (by filter_upwards [eventually_ge_atTop (0 : ℝ)] with r hr
            exact sub_pos.mpr (hκ.apply_lt_one hr))
    refine (tendsto_atTop_add_const_right _ (-1) (tendsto_inv_nhdsGT_zero.comp hsub)).congr' ?_
    filter_upwards [eventually_ge_atTop (0 : ℝ)] with r hr
    have hne : 1 - κ r ≠ 0 := sub_ne_zero.mpr (hκ.apply_lt_one hr).ne'
    dsimp only [Function.comp_def]; field_simp [hne]; ring

end ClassKOneBasic

/-! ## 2. Integral Density Characterization and Derivative Positivity Sharpness -/

section IntegralDensity
variable {κ Φ : ℝ → ℝ}

/-- Every derivative `Φ` of a class-$\mathcal{K}^1$ function within `[0, ∞)` is nonnegative. -/
theorem IsClassKOne.deriv_nonneg_of_hasDerivWithinAt (hκ : IsClassKOne κ)
    (hderiv : ∀ r ≥ 0, HasDerivWithinAt κ (Φ r) (Set.Ici 0) r) : ∀ r ≥ 0, 0 ≤ Φ r := by
  intro r hr
  have hd : HasDerivWithinAt κ (Φ r) (Ioi r) r :=
    (hderiv r hr).mono fun x (hx : r < x) ↦ hr.trans hx.le
  rw [hasDerivWithinAt_iff_tendsto_slope,
    sdiff_eq_left.mpr (disjoint_singleton_right.mpr (lt_irrefl r))] at hd
  refine ge_of_tendsto hd ?_
  filter_upwards [self_mem_nhdsWithin] with x (hx : r < x)
  rw [slope_def_field]
  exact div_nonneg (sub_nonneg.mpr (hκ.monotoneOn hr (hr.trans hx.le) hx.le))
    (sub_nonneg.mpr hx.le)

/-- Integral representation `κ r = ∫ z in 0..r, Φ z` on `[0, ∞)` for continuous `Φ = D₊ κ`. -/
theorem IsClassKOne.eq_intervalIntegral_of_hasDerivWithinAt (hκ : IsClassKOne κ)
    (hΦ_cont : ContinuousOn Φ (Set.Ici 0))
    (hderiv : ∀ r ≥ 0, HasDerivWithinAt κ (Φ r) (Set.Ici 0) r) :
    ∀ r ≥ 0, κ r = ∫ z in (0 : ℝ)..r, Φ z := fun r hr ↦ by
  have hint : IntervalIntegrable Φ volume 0 r :=
    (hΦ_cont.mono Icc_subset_Ici_self).intervalIntegrable_of_Icc hr
  have hd : ∀ z ∈ Ioo 0 r, HasDerivWithinAt κ (Φ z) (Ioi z) z :=
    fun z hz ↦ (hderiv z hz.1.le).mono fun x (hx : z < x) ↦ hz.1.le.trans hx.le
  rw [intervalIntegral.integral_eq_sub_of_hasDeriv_right_of_le hr
    (hκ.continuousOn.mono Icc_subset_Ici_self) hd hint, hκ.map_zero, sub_zero]

/-- Improper normalization `IntegrableOn Φ (Ioi 0)` and `∫ z in Ioi 0, Φ z = 1`. -/
theorem IsClassKOne.integrableOn_Ioi_and_integral_eq_one_of_hasDerivWithinAt (hκ : IsClassKOne κ)
    (hΦ_cont : ContinuousOn Φ (Set.Ici 0))
    (hderiv : ∀ r ≥ 0, HasDerivWithinAt κ (Φ r) (Set.Ici 0) r) :
    IntegrableOn Φ (Set.Ioi 0) ∧ ∫ z in Set.Ioi 0, Φ z = 1 := by
  have hΦ_nn := hκ.deriv_nonneg_of_hasDerivWithinAt hderiv
  have hκ_eq := hκ.eq_intervalIntegral_of_hasDerivWithinAt hΦ_cont hderiv
  have hfi : ∀ b : ℝ, IntegrableOn Φ (Ioc 0 b) := fun b ↦
    (le_or_gt b 0).elim (fun hb ↦ Ioc_eq_empty (not_lt.mpr hb) ▸ integrableOn_empty) fun hb ↦
      (intervalIntegrable_iff_integrableOn_Ioc_of_le hb.le).mp
        ((hΦ_cont.mono Icc_subset_Ici_self).intervalIntegrable_of_Icc hb.le)
  have hnorm_lim : Tendsto (fun b : ℝ ↦ ∫ z in (0 : ℝ)..b, ‖Φ z‖) atTop (𝓝 1) := by
    refine hκ.tendsto_atTop.congr' ?_
    filter_upwards [eventually_ge_atTop (0 : ℝ)] with b hb
    rw [hκ_eq b hb, intervalIntegral.integral_of_le hb, intervalIntegral.integral_of_le hb]
    exact setIntegral_congr_fun measurableSet_Ioc fun z hz ↦ by
      rw [Real.norm_eq_abs, abs_of_nonneg (hΦ_nn z hz.1.le)]
  have hint := integrableOn_Ioi_of_intervalIntegral_norm_tendsto 1 0 hfi tendsto_id hnorm_lim
  refine ⟨hint, tendsto_nhds_unique (intervalIntegral_tendsto_integral_Ioi 0 hint tendsto_id) ?_⟩
  exact hκ.tendsto_atTop.congr' <| by
    filter_upwards [eventually_ge_atTop (0 : ℝ)] with b hb using hκ_eq b hb

private lemma hasDerivWithinAt_intervalIntegral_Ici {Ψ : ℝ → ℝ} (hΨ_cont : ContinuousOn Ψ (Ici 0)) :
    ContinuousOn (fun r ↦ ∫ z in (0 : ℝ)..r, Ψ z) (Ici 0) ∧
      ∀ r ≥ 0, HasDerivWithinAt (fun u ↦ ∫ z in (0 : ℝ)..u, Ψ z) (Ψ r) (Ici 0) r := by
  let Ψ₀ : ℝ → ℝ := fun x ↦ Ψ (max x 0)
  have hΨ₀ : Continuous Ψ₀ :=
    hΨ_cont.comp_continuous (continuous_id.max continuous_const) fun x ↦ le_max_right x 0
  have heq : EqOn (fun u ↦ ∫ z in (0 : ℝ)..u, Ψ₀ z) (fun u ↦ ∫ z in (0 : ℝ)..u, Ψ z) (Ici 0) :=
    fun u (hu : 0 ≤ u) ↦ intervalIntegral.integral_congr fun z hz ↦ by
      simp [Ψ₀, max_eq_left ((uIcc_of_le hu ▸ hz).1)]
  refine ⟨(intervalIntegral.continuous_primitive (fun a b ↦ hΨ₀.intervalIntegrable a b)
    0).continuousOn.congr heq.symm, fun r hr ↦ ?_⟩
  have hd₀ : HasDerivWithinAt (fun u ↦ ∫ z in (0 : ℝ)..u, Ψ₀ z) (Ψ r) (Ici 0) r := by
    simpa [Ψ₀, max_eq_left hr] using (intervalIntegral.integral_hasDerivAt_right
      (hΨ₀.intervalIntegrable 0 r) hΨ₀.stronglyMeasurable.stronglyMeasurableAtFilter
      hΨ₀.continuousAt).hasDerivWithinAt (s := Ici 0)
  exact hd₀.congr (fun u hu ↦ (heq hu).symm) (heq hr).symm

/-- Characterization of continuous strictly positive integral densities on `[0, ∞)`. -/
theorem IsClassKOne.exists_pos_density_iff (hκ : IsClassKOne κ)
    (hΦ_cont : ContinuousOn Φ (Set.Ici 0))
    (hderiv : ∀ r ≥ 0, HasDerivWithinAt κ (Φ r) (Set.Ici 0) r) :
    (∃ Ψ : ℝ → ℝ, ContinuousOn Ψ (Set.Ici 0) ∧ (∀ r ≥ 0, 0 < Ψ r) ∧
      ∀ r ≥ 0, κ r = ∫ z in (0 : ℝ)..r, Ψ z) ↔ ∀ r ≥ 0, 0 < Φ r := by
  refine ⟨?_, fun hpos ↦ ⟨Φ, hΦ_cont, hpos,
    hκ.eq_intervalIntegral_of_hasDerivWithinAt hΦ_cont hderiv⟩⟩
  rintro ⟨Ψ, hΨ_cont, hΨ_pos, hΨ_eq⟩ r hr
  have hdΨ := ((hasDerivWithinAt_intervalIntegral_Ici hΨ_cont).2 r hr).congr
    (fun u hu ↦ hΨ_eq u hu) (hΨ_eq r hr)
  have heq : Ψ r = Φ r := (hdΨ.derivWithin (uniqueDiffOn_Ici 0 r hr)).symm.trans
    ((hderiv r hr).derivWithin (uniqueDiffOn_Ici 0 r hr))
  exact heq ▸ hΨ_pos r hr

/-- Smooth boundary-degenerate class-$\mathcal{K}^1$ witness `(r / (r + 1)) ^ 2`. -/
noncomputable def classKOneSq (r : ℝ) : ℝ := (r / (r + 1)) ^ 2

theorem classKOneSq_def (r : ℝ) : classKOneSq r = (r / (r + 1)) ^ 2 := rfl

/-- `ODE.classKOneSq` belongs to class $\mathcal{K}^1$. -/
theorem isClassKOne_classKOneSq : IsClassKOne classKOneSq := by
  convert (isClassKInf_id.div_add_one).rpow (p := 2) two_pos using 1; ext r; simp [classKOneSq_def]

/-- Derivative `2 * r / (r + 1) ^ 3` of `ODE.classKOneSq` for `-1 < r`. -/
theorem hasDerivAt_classKOneSq {r : ℝ} (hr : -1 < r) :
    HasDerivAt classKOneSq (2 * r / (r + 1) ^ 3) r := by
  have hne : r + 1 ≠ 0 := by linarith
  exact (((hasDerivAt_id' r).div ((hasDerivAt_id' r).add_const 1) hne).pow 2).congr_deriv
    (by dsimp; field_simp [hne]; ring)

/-- Right-hand derivative of `ODE.classKOneSq` on `[0, ∞)`. -/
theorem hasDerivWithinAt_classKOneSq {r : ℝ} (hr : 0 ≤ r) :
    HasDerivWithinAt classKOneSq (2 * r / (r + 1) ^ 3) (Set.Ici 0) r :=
  (hasDerivAt_classKOneSq (by linarith)).hasDerivWithinAt

/-- `ODE.classKOneSq` admits no continuous strictly positive density on `[0, ∞)`. -/
theorem not_exists_pos_density_classKOneSq :
    ¬ ∃ Ψ : ℝ → ℝ, ContinuousOn Ψ (Set.Ici 0) ∧ (∀ r ≥ 0, 0 < Ψ r) ∧
      ∀ r ≥ 0, classKOneSq r = ∫ z in (0 : ℝ)..r, Ψ z := by
  have hcont : ContinuousOn (fun r : ℝ ↦ 2 * r / (r + 1) ^ 3) (Ici 0) :=
    (continuousOn_const.mul continuousOn_id).div ((continuousOn_id.add continuousOn_const).pow 3)
      fun r (hr : 0 ≤ r) ↦ pow_ne_zero 3 (by linarith)
  rw [isClassKOne_classKOneSq.exists_pos_density_iff hcont fun _ ↦ hasDerivWithinAt_classKOneSq]
  intro hpos; have h0 := hpos 0 le_rfl; norm_num at h0

/-- If `D₊ κ = Φ` on `[0, ∞)` satisfies `Φ r ≤ Φ 0` for all `r ≥ 0`, then `0 < Φ 0`. -/
theorem IsClassKOne.pos_at_zero_of_hasDerivWithinAt_le_zero (hκ : IsClassKOne κ)
    (hderiv : ∀ r ≥ 0, HasDerivWithinAt κ (Φ r) (Set.Ici 0) r)
    (hle : ∀ r ≥ 0, Φ r ≤ Φ 0) : 0 < Φ 0 := by
  by_contra! hnonpos
  have hanti : AntitoneOn κ (Ici 0) := by
    refine antitoneOn_of_deriv_nonpos (convex_Ici 0) hκ.continuousOn ?_ ?_
    · rw [interior_Ici]; exact fun r (hr : 0 < r) ↦
        ((hderiv r hr.le).hasDerivAt (Ici_mem_nhds hr)).differentiableAt.differentiableWithinAt
    · rw [interior_Ici]; intro r (hr : 0 < r)
      rw [((hderiv r hr.le).hasDerivAt (Ici_mem_nhds hr)).deriv]; exact (hle r hr.le).trans hnonpos
  exact not_lt_of_ge (hanti le_rfl zero_le_one zero_le_one)
    (hκ.strictMonoOn le_rfl zero_le_one zero_lt_one)

/-- Smooth interior-degenerate class-$\mathcal{K}^1$ witness `(r ^ 3 + 3 * r) / (r + 1) ^ 3`. -/
noncomputable def classKOneDeg (r : ℝ) : ℝ := (r ^ 3 + 3 * r) / (r + 1) ^ 3

theorem classKOneDeg_def (r : ℝ) : classKOneDeg r = (r ^ 3 + 3 * r) / (r + 1) ^ 3 := rfl

/-- Derivative `3 * (r - 1) ^ 2 / (r + 1) ^ 4` of `ODE.classKOneDeg` for `-1 < r`. -/
theorem hasDerivAt_classKOneDeg {r : ℝ} (hr : -1 < r) :
    HasDerivAt classKOneDeg (3 * (r - 1) ^ 2 / (r + 1) ^ 4) r := by
  have hne : r + 1 ≠ 0 := by linarith
  exact ((((hasDerivAt_id' r).pow 3).add ((hasDerivAt_id' r).const_mul 3)).div
    (((hasDerivAt_id' r).add_const 1).pow 3) (pow_ne_zero 3 hne)).congr_deriv
    (by dsimp; field_simp [hne]; ring)

/-- `ODE.classKOneDeg` belongs to class $\mathcal{K}^1$. -/
theorem isClassKOne_classKOneDeg : IsClassKOne classKOneDeg := by
  have hcont : ContinuousOn classKOneDeg (Ici 0) :=
    fun r (hr : 0 ≤ r) ↦ (hasDerivAt_classKOneDeg (by linarith)).continuousAt.continuousWithinAt
  have hd_pos : ∀ {r : ℝ}, -1 < r → r ≠ 1 → 0 < deriv classKOneDeg r := fun hr hne ↦ by
    rw [(hasDerivAt_classKOneDeg hr).deriv]
    exact div_pos (mul_pos (by norm_num) (sq_pos_of_ne_zero (sub_ne_zero.mpr hne)))
      (pow_pos (by linarith) 4)
  have hmono₁ : StrictMonoOn classKOneDeg (Icc 0 1) :=
    strictMonoOn_of_deriv_pos (convex_Icc 0 1) (hcont.mono Icc_subset_Ici_self) <| by
      rw [interior_Icc]; exact fun r hr ↦ hd_pos (by linarith [hr.1]) hr.2.ne
  have hmono₂ : StrictMonoOn classKOneDeg (Ici 1) :=
    strictMonoOn_of_deriv_pos (convex_Ici 1) (hcont.mono (Ici_subset_Ici.mpr zero_le_one)) <| by
      rw [interior_Ici]; exact fun r (hr : 1 < r) ↦ hd_pos (by linarith) hr.ne'
  rw [isClassKOne_iff, isClassK_iff]
  refine ⟨⟨hcont, by simp [classKOneDeg_def], fun a ha b hb hab ↦ ?_⟩, ?_⟩
  · exact (le_or_gt b 1).elim (fun hb1 ↦ hmono₁ ⟨ha, hab.le.trans hb1⟩ ⟨hb, hb1⟩ hab) fun hb1 ↦
      (le_or_gt 1 a).elim (fun ha1 ↦ hmono₂ ha1 hb1.le hab) fun ha1 ↦
        (hmono₁ ⟨ha, ha1.le⟩ ⟨zero_le_one, le_rfl⟩ ha1).trans (hmono₂ le_rfl hb1.le hb1)
  · have hinv : Tendsto (fun r : ℝ ↦ (r + 1)⁻¹) atTop (𝓝 0) :=
      tendsto_inv_atTop_zero.comp (tendsto_atTop_add_const_right _ 1 tendsto_id)
    have hpoly : Tendsto (fun r : ℝ ↦
        1 - 3 * (r + 1)⁻¹ + 6 * ((r + 1)⁻¹) ^ 2 - 4 * ((r + 1)⁻¹) ^ 3) atTop (𝓝 1) := by
      simpa using ((tendsto_const_nhds.sub (hinv.const_mul 3)).add
        ((hinv.pow 2).const_mul 6)).sub ((hinv.pow 3).const_mul 4)
    refine hpoly.congr' ?_
    filter_upwards [eventually_ge_atTop (0 : ℝ)] with r hr
    have hne : r + 1 ≠ 0 := by linarith
    rw [classKOneDeg_def]; field_simp [hne]; ring

/-- Global derivative bound `3 * (r - 1) ^ 2 / (r + 1) ^ 4 ≤ 3` on `[0, ∞)`. -/
theorem deriv_classKOneDeg_le_at_zero {r : ℝ} (hr : 0 ≤ r) :
    3 * (r - 1) ^ 2 / (r + 1) ^ 4 ≤ 3 := by
  rw [div_le_iff₀ (pow_pos (by linarith) 4)]
  have hdiff : 3 * (r + 1) ^ 4 - 3 * (r - 1) ^ 2 =
      3 * r * (r ^ 3 + 4 * r ^ 2 + 5 * r + 6) := by ring
  nlinarith [sq_nonneg r, pow_nonneg hr 3]

/-- The derivative of `ODE.classKOneDeg` vanishes at the interior point `r = 1`. -/
theorem deriv_classKOneDeg_one_eq_zero : deriv classKOneDeg 1 = 0 := by
  simpa using (hasDerivAt_classKOneDeg (by norm_num : (-1 : ℝ) < 1)).deriv

/-- Converse density construction for continuous `Φ > 0` on `(0, ∞)` with unit integral. -/
theorem isClassKOne_intervalIntegral_of_pos_on_Ioi (hΦ_cont : ContinuousOn Φ (Set.Ici 0))
    (hΦ_pos : ∀ z > 0, 0 < Φ z) (hΦ_int : IntegrableOn Φ (Set.Ioi 0))
    (hΦ_int_eq : ∫ z in Set.Ioi 0, Φ z = 1) : IsClassKOne (fun r ↦ ∫ z in (0 : ℝ)..r, Φ z) := by
  obtain ⟨hcont, hderiv⟩ := hasDerivWithinAt_intervalIntegral_Ici hΦ_cont
  rw [isClassKOne_iff, isClassK_iff]
  refine ⟨⟨hcont, intervalIntegral.integral_same,
    strictMonoOn_of_deriv_pos (convex_Ici 0) hcont ?_⟩,
    hΦ_int_eq ▸ intervalIntegral_tendsto_integral_Ioi 0 hΦ_int tendsto_id⟩
  rw [interior_Ici]; intro r (hr : 0 < r)
  rw [((hderiv r hr.le).hasDerivAt (Ici_mem_nhds hr)).deriv]; exact hΦ_pos r hr

end IntegralDensity

/-! ## 3. Canonical Special-Function Families of Class $\mathcal{K}^1$ -/

section CanonicalFamilies
variable {a a₁ a₂ r y : ℝ}

/-- Scaled arctangent comparison function `(2 / π) * arctan (a * r)`. -/
noncomputable def arctanClassKOne (a r : ℝ) : ℝ := (2 / Real.pi) * Real.arctan (a * r)

theorem arctanClassKOne_def (a r : ℝ) :
    arctanClassKOne a r = (2 / Real.pi) * Real.arctan (a * r) := rfl

/-- Derivative `2 * a / (π * (1 + (a * r) ^ 2))` of `ODE.arctanClassKOne`. -/
theorem hasDerivAt_arctanClassKOne (a r : ℝ) :
    HasDerivAt (arctanClassKOne a) (2 * a / (Real.pi * (1 + (a * r) ^ 2))) r :=
  ((((hasDerivAt_id' r).const_mul a).arctan).const_mul (2 / Real.pi)).congr_deriv
    (by field_simp [Real.pi_ne_zero])

/-- Strict positivity of the derivative of `ODE.arctanClassKOne` for `0 < a`. -/
theorem deriv_arctanClassKOne_pos (ha : 0 < a) (r : ℝ) : 0 < deriv (arctanClassKOne a) r := by
  rw [(hasDerivAt_arctanClassKOne a r).deriv]; positivity

/-- The derivative of `ODE.arctanClassKOne` is bounded above by its value at `0` for `0 < a`. -/
theorem deriv_arctanClassKOne_le_zero (ha : 0 < a) (r : ℝ) :
    deriv (arctanClassKOne a) r ≤ deriv (arctanClassKOne a) 0 := by
  rw [(hasDerivAt_arctanClassKOne a r).deriv, (hasDerivAt_arctanClassKOne a 0).deriv]
  simp only [mul_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, add_zero, mul_one]
  exact div_le_div_of_nonneg_left (by positivity) Real.pi_pos
    (le_mul_of_one_le_right Real.pi_pos.le (le_add_of_nonneg_right (sq_nonneg _)))

/-- For `0 < a`, `ODE.arctanClassKOne a` belongs to class $\mathcal{K}^1$. -/
theorem isClassKOne_arctanClassKOne (ha : 0 < a) : IsClassKOne (arctanClassKOne a) := by
  have hdiff : Differentiable ℝ (arctanClassKOne a) :=
    fun r ↦ (hasDerivAt_arctanClassKOne a r).differentiableAt
  rw [isClassKOne_iff, isClassK_iff]
  refine ⟨⟨hdiff.continuous.continuousOn, by simp [arctanClassKOne_def],
    (strictMono_of_deriv_pos (deriv_arctanClassKOne_pos ha)).strictMonoOn (Ici 0)⟩, ?_⟩
  have hlim := ((Real.tendsto_arctan_atTop.mono_right nhdsWithin_le_nhds).comp
    (Tendsto.const_mul_atTop ha tendsto_id)).const_mul (2 / Real.pi)
  have hone : (2 / Real.pi) * (Real.pi / 2) = 1 := by field_simp [Real.pi_ne_zero]
  rw [funext (arctanClassKOne_def a)]; simpa only [Function.comp_def, id_eq, hone] using hlim

/-- Closed-form inverse `(1 / a) * tan (π / 2 * y)` of `ODE.arctanClassKOne a` on `[0, 1)`. -/
theorem classKOneInv_arctanClassKOne (ha : 0 < a) (hy0 : 0 ≤ y) (hy1 : y < 1) :
    classKOneInv (arctanClassKOne a) y = (1 / a) * Real.tan (Real.pi / 2 * y) := by
  have hθ0 : 0 ≤ Real.pi / 2 * y := mul_nonneg (by positivity) hy0
  have hθ1 : Real.pi / 2 * y < Real.pi / 2 := by nlinarith [Real.pi_pos]
  refine classKOneInv_eq_of_apply (isClassKOne_arctanClassKOne ha)
    (mul_nonneg (one_div_nonneg.mpr ha.le)
      (Real.tan_nonneg_of_nonneg_of_le_pi_div_two hθ0 hθ1.le)) ?_
  rw [arctanClassKOne_def, ← mul_assoc, mul_one_div_cancel ha.ne', one_mul,
    Real.arctan_tan (by linarith [Real.pi_pos]) hθ1]; field_simp [Real.pi_ne_zero]

/-- Rational saturation comparison function `r / (r + a)`. -/
noncomputable def ratClassKOne (a r : ℝ) : ℝ := r / (r + a)

theorem ratClassKOne_def (a r : ℝ) : ratClassKOne a r = r / (r + a) := rfl

/-- Derivative `a / (r + a) ^ 2` of `ODE.ratClassKOne` on `[0, ∞)` for `0 < a`. -/
theorem hasDerivAt_ratClassKOne (ha : 0 < a) (hr : 0 ≤ r) :
    HasDerivAt (ratClassKOne a) (a / (r + a) ^ 2) r :=
  ((hasDerivAt_id' r).div ((hasDerivAt_id' r).add_const a) (by linarith)).congr_deriv (by ring)

/-- Strict positivity of the derivative of `ODE.ratClassKOne` on `[0, ∞)` for `0 < a`. -/
theorem deriv_ratClassKOne_pos (ha : 0 < a) (hr : 0 ≤ r) : 0 < deriv (ratClassKOne a) r := by
  rw [(hasDerivAt_ratClassKOne ha hr).deriv]; exact div_pos ha (pow_pos (by linarith) 2)

/-- The derivative of `ODE.ratClassKOne` on `[0, ∞)` is bounded above by its value at `0`. -/
theorem deriv_ratClassKOne_le_zero (ha : 0 < a) (hr : 0 ≤ r) :
    deriv (ratClassKOne a) r ≤ deriv (ratClassKOne a) 0 := by
  rw [(hasDerivAt_ratClassKOne ha hr).deriv, (hasDerivAt_ratClassKOne ha le_rfl).deriv, zero_add]
  exact div_le_div_of_nonneg_left ha.le (pow_pos ha 2) (by nlinarith)

/-- For `0 < a`, `ODE.ratClassKOne a` belongs to class $\mathcal{K}^1$. -/
theorem isClassKOne_ratClassKOne (ha : 0 < a) : IsClassKOne (ratClassKOne a) := by
  convert (isClassKInf_mul_left (inv_pos.mpr ha)).div_add_one using 1
  ext r; rw [ratClassKOne_def]; field_simp [ha.ne']

/-- Closed-form inverse `a * y / (1 - y)` of `ODE.ratClassKOne a` on `[0, 1)`. -/
theorem classKOneInv_ratClassKOne (ha : 0 < a) (hy0 : 0 ≤ y) (hy1 : y < 1) :
    classKOneInv (ratClassKOne a) y = a * y / (1 - y) := by
  have hy' : 0 < 1 - y := sub_pos.mpr hy1
  refine classKOneInv_eq_of_apply (isClassKOne_ratClassKOne ha)
    (div_nonneg (mul_nonneg ha.le hy0) hy'.le) ?_
  have hsum : a * y / (1 - y) + a = a / (1 - y) := by field_simp [hy'.ne']; ring
  rw [ratClassKOne_def, hsum, div_div_div_cancel_right₀ hy'.ne', mul_div_cancel_left₀ y ha.ne']

/-- Exponential saturation comparison function `1 - a ^ (-r)`. -/
noncomputable def expClassKOne (a r : ℝ) : ℝ := 1 - a ^ (-r)

theorem expClassKOne_def (a r : ℝ) : expClassKOne a r = 1 - a ^ (-r) := rfl

/-- Derivative `log a * a ^ (-r)` of `ODE.expClassKOne` for `1 < a`. -/
theorem hasDerivAt_expClassKOne (ha : 1 < a) (r : ℝ) :
    HasDerivAt (expClassKOne a) (Real.log a * a ^ (-r)) r :=
  ((((hasDerivAt_id' r).neg).const_rpow (zero_lt_one.trans ha)).const_sub 1).congr_deriv
    (by dsimp; ring)

/-- Strict positivity of the derivative of `ODE.expClassKOne` for `1 < a`. -/
theorem deriv_expClassKOne_pos (ha : 1 < a) (r : ℝ) : 0 < deriv (expClassKOne a) r := by
  rw [(hasDerivAt_expClassKOne ha r).deriv]
  exact mul_pos (Real.log_pos ha) (Real.rpow_pos_of_pos (zero_lt_one.trans ha) (-r))

/-- On `[0, ∞)`, the derivative of `ODE.expClassKOne` is bounded above by its value at `0`. -/
theorem deriv_expClassKOne_le_zero (ha : 1 < a) (hr : 0 ≤ r) :
    deriv (expClassKOne a) r ≤ deriv (expClassKOne a) 0 := by
  rw [(hasDerivAt_expClassKOne ha r).deriv, (hasDerivAt_expClassKOne ha 0).deriv, neg_zero,
    Real.rpow_zero, mul_one]
  exact mul_le_of_le_one_right (Real.log_pos ha).le
    (by simpa using Real.rpow_le_rpow_of_exponent_le ha.le (neg_nonpos.mpr hr))

/-- For `1 < a`, `ODE.expClassKOne a` belongs to class $\mathcal{K}^1$. -/
theorem isClassKOne_expClassKOne (ha : 1 < a) : IsClassKOne (expClassKOne a) := by
  have ha0 : 0 < a := zero_lt_one.trans ha
  have hdiff : Differentiable ℝ (expClassKOne a) :=
    fun r ↦ (hasDerivAt_expClassKOne ha r).differentiableAt
  rw [isClassKOne_iff, isClassK_iff]
  refine ⟨⟨hdiff.continuous.continuousOn, by simp [expClassKOne_def],
    (strictMono_of_deriv_pos (deriv_expClassKOne_pos ha)).strictMonoOn (Ici 0)⟩, ?_⟩
  have hexp : Tendsto (fun r : ℝ ↦ Real.exp (Real.log a * (-r))) atTop (𝓝 0) :=
    Real.tendsto_exp_atBot.comp <|
      (Tendsto.const_mul_atTop_of_neg (neg_lt_zero.mpr (Real.log_pos ha)) tendsto_id).congr
        fun r ↦ by dsimp; ring
  have hlim : Tendsto (fun r : ℝ ↦ 1 - Real.exp (Real.log a * (-r))) atTop (𝓝 1) := by
    simpa using tendsto_const_nhds.sub hexp
  exact hlim.congr fun r ↦ by rw [expClassKOne_def, Real.rpow_def_of_pos ha0]

/-- Closed-form inverse `-log (1 - y) / log a` of `ODE.expClassKOne a` on `[0, 1)` for `1 < a`. -/
theorem classKOneInv_expClassKOne (ha : 1 < a) (hy0 : 0 ≤ y) (hy1 : y < 1) :
    classKOneInv (expClassKOne a) y = -Real.log (1 - y) / Real.log a := by
  have hloga : 0 < Real.log a := Real.log_pos ha
  have hy' : 0 < 1 - y := sub_pos.mpr hy1
  refine classKOneInv_eq_of_apply (isClassKOne_expClassKOne ha)
    (div_nonneg (neg_nonneg.mpr (Real.log_nonpos hy'.le (by linarith))) hloga.le) ?_
  rw [expClassKOne_def, Real.rpow_def_of_pos (zero_lt_one.trans ha)]
  have hmul : Real.log a * -(-Real.log (1 - y) / Real.log a) = Real.log (1 - y) := by
    field_simp [hloga.ne']
  rw [hmul, Real.exp_log hy']; ring

/-- Regularized lower incomplete Gamma comparison function `P(a, r)`. -/
noncomputable def gammaClassKOne (a r : ℝ) : ℝ := TauCeti.regularizedGamma a r

theorem gammaClassKOne_def (a r : ℝ) : gammaClassKOne a r = TauCeti.regularizedGamma a r := rfl

/-- For `0 < a`, `ODE.gammaClassKOne a` belongs to class $\mathcal{K}^1$. -/
theorem isClassKOne_gammaClassKOne (ha : 0 < a) : IsClassKOne (gammaClassKOne a) := by
  rw [isClassKOne_iff, isClassK_iff]
  exact ⟨⟨(TauCeti.continuous_regularizedGamma a).continuousOn,
    TauCeti.regularizedGamma_eq_zero_of_nonpos_right a le_rfl,
    TauCeti.strictMonoOn_regularizedGamma ha⟩, TauCeti.tendsto_regularizedGamma_atTop ha⟩

/-- Compactified regularized incomplete Beta comparison function `I_{r/(r+1)}(a₁, a₂)`. -/
noncomputable def betaClassKOne (a₁ a₂ r : ℝ) : ℝ :=
  TauCeti.regularizedIncompleteBeta a₁ a₂ (r / (r + 1))

theorem betaClassKOne_def (a₁ a₂ r : ℝ) :
    betaClassKOne a₁ a₂ r = TauCeti.regularizedIncompleteBeta a₁ a₂ (r / (r + 1)) := rfl

/-- For `0 < a₁` and `0 < a₂`, `ODE.betaClassKOne a₁ a₂` belongs to class $\mathcal{K}^1$. -/
theorem isClassKOne_betaClassKOne (ha₁ : 0 < a₁) (ha₂ : 0 < a₂) :
    IsClassKOne (betaClassKOne a₁ a₂) := by
  have hrat : IsClassKOne (ratClassKOne 1) := isClassKOne_ratClassKOne one_pos
  rw [isClassKOne_iff, isClassK_iff]
  refine ⟨⟨(TauCeti.continuous_regularizedIncompleteBeta ha₁.ne' a₂).comp_continuousOn
      hrat.continuousOn,
    by simp [betaClassKOne_def, TauCeti.regularizedIncompleteBeta_eq_zero_of_nonpos ha₁.ne' a₂],
    fun x hx y hy hxy ↦ TauCeti.strictMonoOn_regularizedIncompleteBeta ha₁ ha₂
      ⟨hrat.apply_nonneg hx, (hrat.apply_lt_one hx).le⟩
      ⟨hrat.apply_nonneg hy, (hrat.apply_lt_one hy).le⟩ (hrat.strictMonoOn hx hy hxy)⟩, ?_⟩
  have hlim := (TauCeti.continuous_regularizedIncompleteBeta ha₁.ne' a₂).continuousAt.tendsto.comp
    hrat.tendsto_atTop
  rw [TauCeti.regularizedIncompleteBeta_eq_one_of_one_le ha₁.le ha₂ le_rfl] at hlim; exact hlim

/-- At parameters `(2, 1)`, `ODE.betaClassKOne 2 1` agrees on `[0, ∞)` with `ODE.classKOneSq`. -/
theorem betaClassKOne_two_one_eq_classKOneSq (hr : 0 ≤ r) :
    betaClassKOne 2 1 r = classKOneSq r := by
  rw [betaClassKOne_def, TauCeti.regularizedIncompleteBeta_one_right (by norm_num : (0 : ℝ) < 2)
    (div_nonneg hr (by linarith)) ((div_le_one (by linarith)).mpr (by linarith)),
    Real.rpow_two, classKOneSq_def]

end CanonicalFamilies

/-! ## 4. Signed Power Compressions and Maximal-Monotone Signum Resolvents -/

section SignumResolvent

private lemma odd_ext_eq_of_nonneg {g : ℝ → ℝ} (hg0 : g 0 = 0) {x : ℝ} (hx : 0 ≤ x) :
    g |x| * scalarSgn x = g x :=
  hx.eq_or_lt.elim (fun h ↦ by simp [← h, hg0]) fun h ↦ by
    rw [abs_of_pos h, scalarSgn_of_pos h, mul_one]

private lemma odd_ext_eq_of_nonpos {g : ℝ → ℝ} (hg0 : g 0 = 0) {x : ℝ} (hx : x ≤ 0) :
    g |x| * scalarSgn x = -g (-x) :=
  hx.eq_or_lt.elim (fun h ↦ by simp [h, hg0]) fun h ↦ by
    rw [abs_of_neg h, scalarSgn_of_neg h, mul_neg_one]

private lemma continuousOn_odd_ext_Ioo {g : ℝ → ℝ} {B : ℝ} (hB : 0 < B) (hg0 : g 0 = 0)
    (hg : ContinuousOn g (Ico 0 B)) :
    ContinuousOn (fun x ↦ g |x| * scalarSgn x) (Ioo (-B) B) := by
  intro x hx
  rcases lt_trichotomy x 0 with hx0 | rfl | hx0
  · have hc : ContinuousAt g (-x) := (hg (-x) ⟨by linarith, by linarith [hx.1]⟩).continuousAt
      (Ico_mem_nhds (by linarith) (by linarith [hx.1]))
    refine ((hc.comp continuous_neg.continuousAt).neg.congr ?_).continuousWithinAt
    filter_upwards [Iio_mem_nhds hx0] with y hy using (odd_ext_eq_of_nonpos hg0 hy.out.le).symm
  · have h1 : ContinuousWithinAt (fun y ↦ g |y| * scalarSgn y) (Ico 0 B) 0 :=
      (hg 0 ⟨le_rfl, hB⟩).congr (fun _ hy ↦ odd_ext_eq_of_nonneg hg0 hy.1) (by simp [hg0])
    have hg0' : ContinuousWithinAt g (Ico 0 B) (-(0 : ℝ)) := by simpa using hg 0 ⟨le_rfl, hB⟩
    have h2 : ContinuousWithinAt (fun y ↦ g |y| * scalarSgn y) (Ioc (-B) 0) 0 :=
      ((hg0'.comp (s := Ioc (-B) 0) continuous_neg.continuousWithinAt
        (fun _ hy ↦ ⟨by linarith [hy.2], by linarith [hy.1]⟩)).neg).congr
        (fun _ hy ↦ odd_ext_eq_of_nonpos hg0 hy.2) (by simp [hg0])
    have hunion : Ico (0 : ℝ) B ∪ Ioc (-B) 0 = Ioo (-B) B := by
      ext y; simp only [mem_union, mem_Ico, mem_Ioc, mem_Ioo]
      exact ⟨fun h ↦ h.elim (fun hy ↦ ⟨by linarith, hy.2⟩) (fun hy ↦ ⟨hy.1, by linarith⟩),
        fun hy ↦ (le_or_gt 0 y).imp (fun hy0 ↦ ⟨hy0, hy.2⟩) (fun hy0 ↦ ⟨hy.1, hy0.le⟩)⟩
    simpa only [hunion] using h1.union h2
  · have hc : ContinuousAt g x := (hg x ⟨hx0.le, hx.2⟩).continuousAt (Ico_mem_nhds hx0 hx.2)
    refine (hc.congr ?_).continuousWithinAt
    filter_upwards [Ioi_mem_nhds hx0] with y hy using (odd_ext_eq_of_nonneg hg0 hy.out.le).symm

private lemma monotoneOn_odd_ext_Ioo {g : ℝ → ℝ} {B : ℝ} (hg0 : g 0 = 0)
    (hg : MonotoneOn g (Ico 0 B)) : MonotoneOn (fun x ↦ g |x| * scalarSgn x) (Ioo (-B) B) := by
  intro x hx y hy hxy; dsimp only
  rcases le_or_gt 0 x with hx0 | hx0
  · rw [odd_ext_eq_of_nonneg hg0 hx0, odd_ext_eq_of_nonneg hg0 (hx0.trans hxy)]
    exact hg ⟨hx0, hx.2⟩ ⟨hx0.trans hxy, hy.2⟩ hxy
  · rcases le_or_gt y 0 with hy0 | hy0
    · rw [odd_ext_eq_of_nonpos hg0 hx0.le, odd_ext_eq_of_nonpos hg0 hy0, neg_le_neg_iff]
      exact hg ⟨by linarith, by linarith [hy.1]⟩ ⟨by linarith, by linarith [hx.1]⟩ (by linarith)
    · rw [odd_ext_eq_of_nonpos hg0 hx0.le, odd_ext_eq_of_nonneg hg0 hy0.le]
      have hgx : 0 ≤ g (-x) := hg0 ▸ hg ⟨le_rfl, by linarith [hx.1, hx.2]⟩
        ⟨by linarith, by linarith [hx.1]⟩ (by linarith)
      linarith [hg0 ▸ hg ⟨le_rfl, hy0.trans hy.2⟩ ⟨hy0.le, hy.2⟩ hy0.le]

private lemma strictMono_odd_ext {g : ℝ → ℝ} (hg0 : g 0 = 0) (hg : StrictMonoOn g (Ici 0)) :
    StrictMono (fun x ↦ g |x| * scalarSgn x) := by
  intro x y hxy; dsimp only
  rcases le_or_gt 0 x with hx0 | hx0
  · rw [odd_ext_eq_of_nonneg hg0 hx0, odd_ext_eq_of_nonneg hg0 (hx0.trans hxy.le)]
    exact hg hx0 (hx0.trans hxy.le) hxy
  · rcases le_or_gt y 0 with hy0 | hy0
    · rw [odd_ext_eq_of_nonpos hg0 hx0.le, odd_ext_eq_of_nonpos hg0 hy0, neg_lt_neg_iff]
      exact hg (neg_nonneg.mpr hy0) (neg_nonneg.mpr hx0.le) (neg_lt_neg hxy)
    · rw [odd_ext_eq_of_nonpos hg0 hx0.le, odd_ext_eq_of_nonneg hg0 hy0.le]
      linarith [hg0 ▸ hg le_rfl (neg_nonneg.mpr hx0.le) (neg_pos.mpr hx0),
        hg0 ▸ hg le_rfl hy0.le hy0]

/-- Signed class-$\mathcal{K}^1$ power compression `y_{ρ₂}(x) = κ(|x|)^(1 - ρ₂) * sgn₀(x)`. -/
noncomputable def signedClassKOnePow (κ : ℝ → ℝ) (ρ₂ x : ℝ) : ℝ := κ |x| ^ (1 - ρ₂) * scalarSgn x

theorem signedClassKOnePow_def (κ : ℝ → ℝ) (ρ₂ x : ℝ) :
    signedClassKOnePow κ ρ₂ x = κ |x| ^ (1 - ρ₂) * scalarSgn x := rfl

@[simp, grind =] theorem signedClassKOnePow_zero (κ : ℝ → ℝ) (ρ₂ : ℝ) :
    signedClassKOnePow κ ρ₂ 0 = 0 := by simp [signedClassKOnePow_def]

@[simp, grind =] theorem signedClassKOnePow_neg (κ : ℝ → ℝ) (ρ₂ x : ℝ) :
    signedClassKOnePow κ ρ₂ (-x) = -signedClassKOnePow κ ρ₂ x := by simp [signedClassKOnePow_def]

/-- Signed decompression `y_{ρ₂}⁻¹(w) = κ⁻¹(|w|^(1 / (1 - ρ₂))) * sgn₀(w)`. -/
noncomputable def signedClassKOnePowInv (κ : ℝ → ℝ) (ρ₂ w : ℝ) : ℝ :=
  classKOneInv κ (|w| ^ (1 / (1 - ρ₂))) * scalarSgn w

theorem signedClassKOnePowInv_def (κ : ℝ → ℝ) (ρ₂ w : ℝ) :
    signedClassKOnePowInv κ ρ₂ w = classKOneInv κ (|w| ^ (1 / (1 - ρ₂))) * scalarSgn w := rfl

@[simp, grind =] theorem signedClassKOnePowInv_zero (κ : ℝ → ℝ) (ρ₂ : ℝ) :
    signedClassKOnePowInv κ ρ₂ 0 = 0 := by simp [signedClassKOnePowInv_def]

@[simp, grind =] theorem signedClassKOnePowInv_neg (κ : ℝ → ℝ) (ρ₂ w : ℝ) :
    signedClassKOnePowInv κ ρ₂ (-w) = -signedClassKOnePowInv κ ρ₂ w := by
  simp [signedClassKOnePowInv_def]

/-- Set-valued shifted class-$\mathcal{K}^1$ signum operator `Θ_{ρ₂, α}`. -/
noncomputable def shiftedSignumSet (κ : ℝ → ℝ) (ρ₂ α x : ℝ) : Set ℝ :=
  (fun η ↦ (κ |x| ^ (1 - ρ₂) + α) * η) '' setValuedSgn x

theorem shiftedSignumSet_def (κ : ℝ → ℝ) (ρ₂ α x : ℝ) :
    shiftedSignumSet κ ρ₂ α x = (fun η ↦ (κ |x| ^ (1 - ρ₂) + α) * η) '' setValuedSgn x := rfl

/-- Single-valued branch `θ_{ρ₂, α}(x) = (κ(|x|)^(1 - ρ₂) + α) * sgn₀(x)`. -/
noncomputable def shiftedSignum (κ : ℝ → ℝ) (ρ₂ α x : ℝ) : ℝ :=
  (κ |x| ^ (1 - ρ₂) + α) * scalarSgn x

theorem shiftedSignum_def (κ : ℝ → ℝ) (ρ₂ α x : ℝ) :
    shiftedSignum κ ρ₂ α x = (κ |x| ^ (1 - ρ₂) + α) * scalarSgn x := rfl

@[simp, grind =] theorem shiftedSignum_zero (κ : ℝ → ℝ) (ρ₂ α : ℝ) :
    shiftedSignum κ ρ₂ α 0 = 0 := by simp [shiftedSignum_def]

@[simp, grind =] theorem shiftedSignum_neg (κ : ℝ → ℝ) (ρ₂ α x : ℝ) :
    shiftedSignum κ ρ₂ α (-x) = -shiftedSignum κ ρ₂ α x := by simp [shiftedSignum_def]

/-- Dead-zone shrinkage resolvent `R_{ρ₂, α}(z)`. -/
noncomputable def signumResolvent (κ : ℝ → ℝ) (ρ₂ α z : ℝ) : ℝ :=
  classKOneInv κ (max (|z| - α) 0 ^ (1 / (1 - ρ₂))) * scalarSgn z

theorem signumResolvent_def (κ : ℝ → ℝ) (ρ₂ α z : ℝ) :
    signumResolvent κ ρ₂ α z =
      classKOneInv κ (max (|z| - α) 0 ^ (1 / (1 - ρ₂))) * scalarSgn z := rfl

@[simp, grind =] theorem signumResolvent_zero (κ : ℝ → ℝ) (ρ₂ α : ℝ) :
    signumResolvent κ ρ₂ α 0 = 0 := by simp [signumResolvent_def]

@[simp, grind =] theorem signumResolvent_neg (κ : ℝ → ℝ) (ρ₂ α z : ℝ) :
    signumResolvent κ ρ₂ α (-z) = -signumResolvent κ ρ₂ α z := by simp [signumResolvent_def]

variable {κ : ℝ → ℝ}

/-- `ODE.signedClassKOnePow` preserves the scalar sign of `x` for class $\mathcal{K}^1$. -/
theorem scalarSgn_signedClassKOnePow (hκ : IsClassKOne κ) (ρ₂ x : ℝ) :
    scalarSgn (signedClassKOnePow κ ρ₂ x) = scalarSgn x := by
  have hpos : ∀ u > 0, scalarSgn (signedClassKOnePow κ ρ₂ u) = 1 := fun u hu ↦ by
    rw [signedClassKOnePow_def, scalarSgn_of_pos hu, mul_one, scalarSgn_of_pos
      (Real.rpow_pos_of_pos (hκ.isClassK.pos (abs_pos.mpr hu.ne')) _)]
  rcases lt_trichotomy x 0 with hx | rfl | hx
  · rw [← neg_neg x, signedClassKOnePow_neg, scalarSgn_neg, scalarSgn_neg,
      hpos (-x) (neg_pos.mpr hx), scalarSgn_of_pos (neg_pos.mpr hx)]
  · simp
  · rw [hpos x hx, scalarSgn_of_pos hx]

/-- For `ρ₂ < 1`, `|signedClassKOnePow κ ρ₂ x| < 1` for all `x ∈ ℝ`. -/
theorem abs_signedClassKOnePow_lt_one (hκ : IsClassKOne κ) {ρ₂ : ℝ} (hρ₂ : ρ₂ < 1) (x : ℝ) :
    |signedClassKOnePow κ ρ₂ x| < 1 := by
  have hκp : IsClassKOne (fun r ↦ κ r ^ (1 - ρ₂)) := hκ.rpow (sub_pos.mpr hρ₂)
  rw [signedClassKOnePow_def, abs_mul, abs_of_nonneg (hκp.apply_nonneg (abs_nonneg x))]
  calc κ |x| ^ (1 - ρ₂) * |scalarSgn x| ≤ κ |x| ^ (1 - ρ₂) * 1 :=
        mul_le_mul_of_nonneg_left (abs_scalarSgn_le_one x) (hκp.apply_nonneg (abs_nonneg x))
    _ < 1 := by simpa using hκp.apply_lt_one (abs_nonneg x)

/-- For `ρ₂ < 1`, `ODE.signedClassKOnePow` maps `ℝ` into `(-1, 1)`. -/
theorem signedClassKOnePow_mem_Ioo (hκ : IsClassKOne κ) {ρ₂ : ℝ} (hρ₂ : ρ₂ < 1) (x : ℝ) :
    signedClassKOnePow κ ρ₂ x ∈ Set.Ioo (-1) 1 :=
  abs_lt.mp (abs_signedClassKOnePow_lt_one hκ hρ₂ x)

/-- Left-inverse identity `signedClassKOnePowInv κ ρ₂ (signedClassKOnePow κ ρ₂ x) = x` on `ℝ`. -/
theorem signedClassKOnePowInv_signedClassKOnePow (hκ : IsClassKOne κ) {ρ₂ : ℝ} (hρ₂ : ρ₂ < 1)
    (x : ℝ) : signedClassKOnePowInv κ ρ₂ (signedClassKOnePow κ ρ₂ x) = x := by
  have hp : 0 < 1 - ρ₂ := sub_pos.mpr hρ₂
  have hκp : IsClassKOne (fun r ↦ κ r ^ (1 - ρ₂)) := hκ.rpow hp
  have hpos_case : ∀ u > 0, signedClassKOnePowInv κ ρ₂ (signedClassKOnePow κ ρ₂ u) = u :=
    fun u hu ↦ by
      have hy : 0 < κ u ^ (1 - ρ₂) := hκp.isClassK.pos hu
      rw [signedClassKOnePow_def, abs_of_pos hu, scalarSgn_of_pos hu, mul_one,
        signedClassKOnePowInv_def, abs_of_pos hy, scalarSgn_of_pos hy, mul_one,
        ← hκ.classKOneInv_rpow hp hy.le, hκp.classKOneInv_apply hu.le]
  rcases lt_trichotomy x 0 with hx | rfl | hx
  · have h := hpos_case (-x) (neg_pos.mpr hx)
    rw [signedClassKOnePow_neg, signedClassKOnePowInv_neg] at h; linarith
  · simp
  · exact hpos_case x hx

/-- Right-inverse identity `signedClassKOnePow κ ρ₂ (signedClassKOnePowInv κ ρ₂ w) = w` on
`(-1, 1)`. -/
theorem signedClassKOnePow_signedClassKOnePowInv (hκ : IsClassKOne κ) {ρ₂ w : ℝ} (hρ₂ : ρ₂ < 1)
    (hw : w ∈ Set.Ioo (-1) 1) : signedClassKOnePow κ ρ₂ (signedClassKOnePowInv κ ρ₂ w) = w := by
  have hp : 0 < 1 - ρ₂ := sub_pos.mpr hρ₂
  have hκp : IsClassKOne (fun r ↦ κ r ^ (1 - ρ₂)) := hκ.rpow hp
  have hpos_case : ∀ u ∈ Ioo (0 : ℝ) 1,
      signedClassKOnePow κ ρ₂ (signedClassKOnePowInv κ ρ₂ u) = u := fun u hu ↦ by
    have hu_pos : 0 < classKOneInv (fun r ↦ κ r ^ (1 - ρ₂)) u :=
      (hκp.classKOneInv_pos_iff hu.1.le hu.2).mpr hu.1
    rw [signedClassKOnePowInv_def, abs_of_pos hu.1, ← hκ.classKOneInv_rpow hp hu.1.le,
      scalarSgn_of_pos hu.1, mul_one, signedClassKOnePow_def, abs_of_pos hu_pos,
      scalarSgn_of_pos hu_pos, mul_one, hκp.apply_classKOneInv hu.1.le hu.2]
  rcases lt_trichotomy w 0 with hw0 | rfl | hw0
  · have h := hpos_case (-w) ⟨neg_pos.mpr hw0, by linarith [hw.1]⟩
    rw [signedClassKOnePowInv_neg, signedClassKOnePow_neg] at h; linarith
  · simp
  · exact hpos_case w ⟨hw0, hw.2⟩

/-- `ODE.signedClassKOnePowInv` preserves the scalar sign on `(-1, 1)` for `ρ₂ < 1`. -/
theorem scalarSgn_signedClassKOnePowInv (hκ : IsClassKOne κ) {ρ₂ w : ℝ} (hρ₂ : ρ₂ < 1)
    (hw : w ∈ Set.Ioo (-1) 1) : scalarSgn (signedClassKOnePowInv κ ρ₂ w) = scalarSgn w := by
  rw [← scalarSgn_signedClassKOnePow hκ ρ₂, signedClassKOnePow_signedClassKOnePowInv hκ hρ₂ hw]

/-- Strict monotonicity of `ODE.signedClassKOnePow` on all of `ℝ` for `ρ₂ < 1`. -/
theorem strictMono_signedClassKOnePow (hκ : IsClassKOne κ) {ρ₂ : ℝ} (hρ₂ : ρ₂ < 1) :
    StrictMono (signedClassKOnePow κ ρ₂) := by
  have hκp := hκ.rpow (sub_pos.mpr hρ₂)
  exact strictMono_odd_ext (g := fun r ↦ κ r ^ (1 - ρ₂)) hκp.map_zero hκp.strictMonoOn

/-- Global continuity of `ODE.signedClassKOnePow` on `ℝ` for `ρ₂ < 1`. -/
theorem continuous_signedClassKOnePow (hκ : IsClassKOne κ) {ρ₂ : ℝ} (hρ₂ : ρ₂ < 1) :
    Continuous (signedClassKOnePow κ ρ₂) := by
  have hκp := hκ.rpow (sub_pos.mpr hρ₂)
  rw [continuous_iff_continuousAt]; intro x
  let B : ℝ := |x| + 1
  have hx : x ∈ Ioo (-B) B := abs_lt.mp (lt_add_one |x|)
  exact ((continuousOn_odd_ext_Ioo (by positivity : 0 < B) hκp.map_zero
    (hκp.continuousOn.mono Ico_subset_Ici_self)) x hx).continuousAt (Ioo_mem_nhds hx.1 hx.2)

/-- Continuity of `ODE.signedClassKOnePowInv` on `(-1, 1)` for `ρ₂ < 1`. -/
theorem continuousOn_signedClassKOnePowInv (hκ : IsClassKOne κ) {ρ₂ : ℝ} (hρ₂ : ρ₂ < 1) :
    ContinuousOn (signedClassKOnePowInv κ ρ₂) (Set.Ioo (-1) 1) := by
  have hp : 0 < 1 - ρ₂ := sub_pos.mpr hρ₂
  have hc := continuousOn_odd_ext_Ioo one_pos (classKOneInv_zero _)
    (hκ.rpow hp).continuousOn_classKOneInv
  refine hc.congr fun w _ ↦ ?_
  dsimp only; rw [signedClassKOnePowInv_def, hκ.classKOneInv_rpow hp (abs_nonneg w)]

/-- Odd homeomorphism `ℝ ≃ₜ (-1, 1)` induced by `ODE.signedClassKOnePow` for `ρ₂ < 1`. -/
noncomputable def IsClassKOne.signedPowHomeomorph (hκ : IsClassKOne κ) {ρ₂ : ℝ} (hρ₂ : ρ₂ < 1) :
    ℝ ≃ₜ Set.Ioo (-1 : ℝ) 1 where
  toFun x := ⟨signedClassKOnePow κ ρ₂ x, signedClassKOnePow_mem_Ioo hκ hρ₂ x⟩
  invFun w := signedClassKOnePowInv κ ρ₂ w
  left_inv x := signedClassKOnePowInv_signedClassKOnePow hκ hρ₂ x
  right_inv w := Subtype.ext (signedClassKOnePow_signedClassKOnePowInv hκ hρ₂ w.property)
  continuous_toFun := (continuous_signedClassKOnePow hκ hρ₂).subtype_mk _
  continuous_invFun :=
    continuousOn_iff_continuous_domRestrict.mp (continuousOn_signedClassKOnePowInv hκ hρ₂)

@[simp] theorem IsClassKOne.signedPowHomeomorph_apply (hκ : IsClassKOne κ) {ρ₂ : ℝ}
    (hρ₂ : ρ₂ < 1) (x : ℝ) : (hκ.signedPowHomeomorph hρ₂ x : ℝ) = signedClassKOnePow κ ρ₂ x := rfl

@[simp] theorem IsClassKOne.signedPowHomeomorph_symm_apply (hκ : IsClassKOne κ) {ρ₂ : ℝ}
    (hρ₂ : ρ₂ < 1) (w : Set.Ioo (-1 : ℝ) 1) :
    (hκ.signedPowHomeomorph hρ₂).symm w = signedClassKOnePowInv κ ρ₂ w := rfl

private noncomputable def resolventProfile (κ : ℝ → ℝ) (ρ₂ α u : ℝ) : ℝ :=
  classKOneInv (fun r ↦ κ r ^ (1 - ρ₂)) (max (u - α) 0)

private lemma resolventProfile_zero (κ : ℝ → ℝ) (ρ₂ : ℝ) {α : ℝ} (hα : 0 < α) :
    resolventProfile κ ρ₂ α 0 = 0 := by
  dsimp [resolventProfile]; rw [zero_sub, max_eq_right (neg_nonpos.mpr hα.le), classKOneInv_zero]

private lemma signumResolvent_eq_odd_ext (hκ : IsClassKOne κ) {ρ₂ : ℝ} (hρ₂ : ρ₂ < 1) (α z : ℝ) :
    signumResolvent κ ρ₂ α z = resolventProfile κ ρ₂ α |z| * scalarSgn z := by
  rw [signumResolvent_def, resolventProfile,
    hκ.classKOneInv_rpow (sub_pos.mpr hρ₂) (le_max_right _ _)]

/-- Continuity of `ODE.signumResolvent` on `(-α - 1, α + 1)` for `ρ₂ < 1` and `0 < α`. -/
theorem continuousOn_signumResolvent (hκ : IsClassKOne κ) {ρ₂ α : ℝ} (hρ₂ : ρ₂ < 1) (hα : 0 < α) :
    ContinuousOn (signumResolvent κ ρ₂ α) (Set.Ioo (-α - 1) (α + 1)) := by
  have hg_cont : ContinuousOn (resolventProfile κ ρ₂ α) (Ico 0 (α + 1)) :=
    (hκ.rpow (sub_pos.mpr hρ₂)).continuousOn_classKOneInv.comp
      ((continuous_id.sub continuous_const).max continuous_const).continuousOn
      fun _ hu ↦ ⟨le_max_right _ _, max_lt (by linarith [hu.2]) zero_lt_one⟩
  have hdom : Ioo (-(α + 1)) (α + 1) = Ioo (-α - 1) (α + 1) := by ring_nf
  rw [← hdom]
  exact (continuousOn_odd_ext_Ioo (by linarith : 0 < α + 1) (resolventProfile_zero κ ρ₂ hα)
    hg_cont).congr fun z _ ↦ signumResolvent_eq_odd_ext hκ hρ₂ α z

/-- Monotonicity of `ODE.signumResolvent` on `(-α - 1, α + 1)` for `ρ₂ < 1` and `0 < α`. -/
theorem monotoneOn_signumResolvent (hκ : IsClassKOne κ) {ρ₂ α : ℝ} (hρ₂ : ρ₂ < 1) (hα : 0 < α) :
    MonotoneOn (signumResolvent κ ρ₂ α) (Set.Ioo (-α - 1) (α + 1)) := by
  have hg_mono : MonotoneOn (resolventProfile κ ρ₂ α) (Ico 0 (α + 1)) := fun _ hu _ hv huv ↦
    (hκ.rpow (sub_pos.mpr hρ₂)).strictMonoOn_classKOneInv.monotoneOn
      ⟨le_max_right _ _, max_lt (by linarith [hu.2]) zero_lt_one⟩
      ⟨le_max_right _ _, max_lt (by linarith [hv.2]) zero_lt_one⟩
      (max_le_max_right 0 (sub_le_sub_right huv α))
  have hdom : Ioo (-(α + 1)) (α + 1) = Ioo (-α - 1) (α + 1) := by ring_nf
  rw [← hdom]
  exact (monotoneOn_odd_ext_Ioo (resolventProfile_zero κ ρ₂ hα) hg_mono).congr
    fun z _ ↦ (signumResolvent_eq_odd_ext hκ hρ₂ α z).symm

/-- Absolute-value formula for `ODE.signumResolvent` when `ρ₂ < 1` and `0 < α`. -/
theorem abs_signumResolvent (κ : ℝ → ℝ) {ρ₂ α : ℝ} (hρ₂ : ρ₂ < 1) (hα : 0 < α) (z : ℝ) :
    |signumResolvent κ ρ₂ α z| = classKOneInv κ (max (|z| - α) 0 ^ (1 / (1 - ρ₂))) := by
  rcases eq_or_ne z 0 with rfl | hz
  · have hp : 1 / (1 - ρ₂) ≠ 0 := one_div_ne_zero (sub_pos.mpr hρ₂).ne'
    rw [signumResolvent_zero, abs_zero, zero_sub, max_eq_right (neg_nonpos.mpr hα.le),
      Real.zero_rpow hp, classKOneInv_zero]
  · have hsgn_abs : |scalarSgn z| = 1 := by rcases lt_or_gt_of_ne hz with h | h <;> simp [h]
    rw [signumResolvent_def, abs_mul, abs_of_nonneg (classKOneInv_nonneg κ _), hsgn_abs, mul_one]

/-- Dead-zone characterization: on `(-α - 1, α + 1)`, `signumResolvent` vanishes iff `|z| ≤ α`. -/
theorem signumResolvent_eq_zero_iff (hκ : IsClassKOne κ) {ρ₂ α z : ℝ} (hρ₂ : ρ₂ < 1) (hα : 0 < α)
    (hz : z ∈ Set.Ioo (-α - 1) (α + 1)) : signumResolvent κ ρ₂ α z = 0 ↔ |z| ≤ α := by
  have hp : 0 < 1 - ρ₂ := sub_pos.mpr hρ₂
  have hz_abs : |z| < α + 1 := abs_lt.mpr ⟨by linarith [hz.1], hz.2⟩
  rw [← abs_eq_zero, abs_signumResolvent κ hρ₂ hα z,
    ← hκ.classKOneInv_rpow hp (le_max_right _ _),
    (hκ.rpow hp).classKOneInv_eq_zero_iff (le_max_right _ _) (max_lt (by linarith) zero_lt_one)]
  exact ⟨fun h ↦ by linarith [le_max_left (|z| - α) 0], fun h ↦ max_eq_right (by linarith)⟩

/-- Left-inverse identity `signumResolvent κ ρ₂ α (shiftedSignum κ ρ₂ α x) = x` on all of `ℝ`. -/
theorem signumResolvent_shiftedSignum (hκ : IsClassKOne κ) {ρ₂ α : ℝ} (hρ₂ : ρ₂ < 1) (hα : 0 < α)
    (x : ℝ) : signumResolvent κ ρ₂ α (shiftedSignum κ ρ₂ α x) = x := by
  have hp : 0 < 1 - ρ₂ := sub_pos.mpr hρ₂
  have hκp : IsClassKOne (fun r ↦ κ r ^ (1 - ρ₂)) := hκ.rpow hp
  have hpos_case : ∀ u > 0, signumResolvent κ ρ₂ α (shiftedSignum κ ρ₂ α u) = u := fun u hu ↦ by
    have hc_pos : 0 < κ |u| ^ (1 - ρ₂) + α :=
      add_pos_of_nonneg_of_pos (hκp.apply_nonneg (abs_nonneg u)) hα
    rw [shiftedSignum_def, scalarSgn_of_pos hu, mul_one, signumResolvent_def, abs_of_pos hc_pos,
      scalarSgn_of_pos hc_pos, mul_one, add_sub_cancel_right,
      max_eq_left (hκp.apply_nonneg (abs_nonneg u)),
      ← hκ.classKOneInv_rpow hp (hκp.apply_nonneg (abs_nonneg u)),
      hκp.classKOneInv_apply (abs_nonneg u), abs_of_pos hu]
  rcases lt_trichotomy x 0 with hx | rfl | hx
  · have h := hpos_case (-x) (neg_pos.mpr hx)
    rw [shiftedSignum_neg, signumResolvent_neg] at h; linarith
  · simp
  · exact hpos_case x hx

/-- Decomposition `Θ_{ρ₂, α}(x) = y_{ρ₂}(x) + α * sgn(x)` of `ODE.shiftedSignumSet` for `ρ₂ < 1`. -/
theorem shiftedSignumSet_eq_add_smul_setValuedSgn (hκ : IsClassKOne κ) {ρ₂ : ℝ} (hρ₂ : ρ₂ < 1)
    (α x : ℝ) :
    shiftedSignumSet κ ρ₂ α x =
      (fun η ↦ signedClassKOnePow κ ρ₂ x + α * η) '' setValuedSgn x := by
  have hp : 1 - ρ₂ ≠ 0 := (sub_pos.mpr hρ₂).ne'
  rw [shiftedSignumSet_def]; refine image_congr fun η hη ↦ ?_
  rcases lt_trichotomy x 0 with hx | rfl | hx
  · rw [setValuedSgn_of_neg hx, mem_singleton_iff] at hη; subst hη
    rw [signedClassKOnePow_def, scalarSgn_of_neg hx]; ring
  · simp [hκ.map_zero, Real.zero_rpow hp]
  · rw [setValuedSgn_of_pos hx, mem_singleton_iff] at hη; subst hη
    rw [signedClassKOnePow_def, scalarSgn_of_pos hx]; ring

/-- Every value of `ODE.shiftedSignumSet` lies in `(-α - 1, α + 1)` when `ρ₂ < 1` and `0 < α`. -/
theorem shiftedSignumSet_subset_Ioo (hκ : IsClassKOne κ) {ρ₂ α : ℝ} (hρ₂ : ρ₂ < 1) (hα : 0 < α)
    (x : ℝ) : shiftedSignumSet κ ρ₂ α x ⊆ Set.Ioo (-α - 1) (α + 1) := by
  have hκp : IsClassKOne (fun r ↦ κ r ^ (1 - ρ₂)) := hκ.rpow (sub_pos.mpr hρ₂)
  rintro z ⟨η, hη, rfl⟩
  have hc0 : 0 ≤ κ |x| ^ (1 - ρ₂) + α := add_nonneg (hκp.apply_nonneg (abs_nonneg x)) hα.le
  have habs : |(κ |x| ^ (1 - ρ₂) + α) * η| < α + 1 := by
    rw [abs_mul, abs_of_nonneg hc0]
    exact (mul_le_of_le_one_right hc0 (mem_setValuedSgn_iff.mp hη).1).trans_lt
      (by linarith [hκp.apply_lt_one (abs_nonneg x)])
  exact ⟨by linarith [(abs_lt.mp habs).1], (abs_lt.mp habs).2⟩

/-- Exact set-valued graph inversion: for `0 < α` and `z ∈ (-α - 1, α + 1)`,
`z ∈ Θ_{ρ₂, α}(x)` holds if and only if `x = R_{ρ₂, α}(z)`. -/
theorem mem_shiftedSignumSet_iff_eq_signumResolvent (hκ : IsClassKOne κ) {ρ₂ α x z : ℝ}
    (hρ₂ : ρ₂ < 1) (hα : 0 < α) (hz : z ∈ Set.Ioo (-α - 1) (α + 1)) :
    z ∈ shiftedSignumSet κ ρ₂ α x ↔ x = signumResolvent κ ρ₂ α z := by
  have hp : 0 < 1 - ρ₂ := sub_pos.mpr hρ₂
  have hκp : IsClassKOne (fun r ↦ κ r ^ (1 - ρ₂)) := hκ.rpow hp
  constructor
  · rintro ⟨η, hη, rfl⟩; dsimp only at hz ⊢
    rcases lt_trichotomy x 0 with hx | rfl | hx
    · rw [setValuedSgn_of_neg hx, mem_singleton_iff] at hη; subst hη
      have hsh : (κ |x| ^ (1 - ρ₂) + α) * (-1) = shiftedSignum κ ρ₂ α x := by
        rw [shiftedSignum_def, scalarSgn_of_neg hx]
      rw [hsh, signumResolvent_shiftedSignum hκ hρ₂ hα x]
    · simp only [abs_zero, hκ.map_zero, Real.zero_rpow hp.ne', zero_add] at hz ⊢
      have hle : |α * η| ≤ α := by
        rw [abs_mul, abs_of_pos hα]
        exact mul_le_of_le_one_right hα.le (mem_setValuedSgn_iff.mp hη).1
      exact ((signumResolvent_eq_zero_iff hκ hρ₂ hα hz).mpr hle).symm
    · rw [setValuedSgn_of_pos hx, mem_singleton_iff] at hη; subst hη
      have hsh : (κ |x| ^ (1 - ρ₂) + α) * 1 = shiftedSignum κ ρ₂ α x := by
        rw [shiftedSignum_def, scalarSgn_of_pos hx]
      rw [hsh, signumResolvent_shiftedSignum hκ hρ₂ hα x]
  · rintro rfl
    rcases le_or_gt |z| α with hzα | hzα
    · rw [(signumResolvent_eq_zero_iff hκ hρ₂ hα hz).mpr hzα, shiftedSignumSet_def,
        abs_zero, hκ.map_zero, Real.zero_rpow hp.ne', zero_add, setValuedSgn_zero]
      refine ⟨z / α, ?_, mul_div_cancel₀ z hα.ne'⟩
      rw [mem_Icc, le_div_iff₀ hα, div_le_iff₀ hα]
      exact ⟨by linarith [(abs_le.mp hzα).1], by linarith [(abs_le.mp hzα).2]⟩
    · have hgt : ∀ u ∈ Ioo α (α + 1), u ∈ shiftedSignumSet κ ρ₂ α (signumResolvent κ ρ₂ α u) :=
        fun u hu ↦ by
          have hu0 : 0 < u := hα.trans hu.1
          have h0 : 0 ≤ |u| - α := by linarith [abs_of_pos hu0, hu.1]
          have h1 : |u| - α < 1 := by linarith [abs_of_pos hu0, hu.2]
          have hres_pos : 0 < signumResolvent κ ρ₂ α u := by
            rw [signumResolvent_def, max_eq_left h0, ← hκ.classKOneInv_rpow hp h0,
              scalarSgn_of_pos hu0, mul_one]
            exact (hκp.classKOneInv_pos_iff h0 h1).mpr (by linarith [abs_of_pos hu0, hu.1])
          rw [shiftedSignumSet_def, setValuedSgn_of_pos hres_pos]
          refine ⟨1, mem_singleton 1, ?_⟩
          rw [abs_signumResolvent κ hρ₂ hα u, max_eq_left h0, ← hκ.classKOneInv_rpow hp h0,
            hκp.apply_classKOneInv h0 h1, abs_of_pos hu0]; ring
      have hzne : z ≠ 0 := by rintro rfl; simp at hzα; linarith
      rcases lt_or_gt_of_ne hzne with hz0 | hz0
      · obtain ⟨η, hη, hη_eq⟩ := hgt (-z) ⟨by linarith [abs_of_neg hz0], by linarith [hz.1]⟩
        rw [signumResolvent_neg] at hη_eq
        exact ⟨-η, by simpa using neg_mem_setValuedSgn_neg hη, by rw [abs_neg] at hη_eq; linarith⟩
      · exact hgt z ⟨by linarith [abs_of_pos hz0], hz.2⟩
end SignumResolvent
end ODE
